/-
The Sidecar fact extractor (design note §8, steps 2–3).

Elaborates a Lean file with info trees enabled and prints, as JSON, one
record per tactic: its source range, the hypotheses it binds (local context
after minus before), the prop-typed free variables its metavariable
assignments mention (= the facts it USES, including what `omega`/`simp`
used silently), and the constants it applies.

The TypeScript walker (sidecar-lean) keys these records by source position
and swaps them in for its name-mention heuristic.

Run inside the project that owns the target file (so its imports resolve):

  lake env lean --run Extract.lean path/to/File.lean > facts.json
-/
import Lean

open Lean Elab Meta

structure Hyp where
  name : String
  type : String
  prop : Bool
  deriving ToJson

structure TacticFacts where
  kind : String
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  binds : Array Hyp
  uses : Array String
  consts : Array String
  deriving ToJson

/-- Pretty-print an expression in a context, defensively. -/
def ppSafe (e : Expr) : MetaM String := do
  try
    return (← Meta.ppExpr e).pretty
  catch _ =>
    return toString e

/-- The hypotheses the goals after have that the goals before lacked. -/
def newHypotheses (mctxBefore mctxAfter : MetavarContext)
    (goalsBefore goalsAfter : List MVarId) : MetaM (Array Hyp) := do
  let mut beforeIds : Std.HashSet FVarId := {}
  for g in goalsBefore do
    if let some d := mctxBefore.findDecl? g then
      for h in d.lctx do
        beforeIds := beforeIds.insert h.fvarId
  let mut out : Array Hyp := #[]
  let mut seen : Std.HashSet FVarId := {}
  for g in goalsAfter do
    if let some d := mctxAfter.findDecl? g then
      for h in d.lctx do
        if !h.isImplementationDetail && !beforeIds.contains h.fvarId && !seen.contains h.fvarId then
          seen := seen.insert h.fvarId
          let (ty, prop) ← Meta.withMCtx mctxAfter <| Meta.withLCtx d.lctx #[] do
            let ty ← ppSafe h.type
            let prop ← try Meta.isProp h.type catch _ => pure false
            pure (ty, prop)
          out := out.push { name := toString h.userName, type := ty, prop := prop }
  return out

/-- Free variables of `e`, skipping metavariable applications: an unassigned
mvar stands for the REST of the proof (a `have`'s continuation), and its
arguments would smear the whole future onto this tactic. -/
partial def fvarsOutsideMVarApps (e : Expr) : Std.HashSet FVarId :=
  go e {}
where
  go (e : Expr) (acc : Std.HashSet FVarId) : Std.HashSet FVarId :=
    if !e.hasFVar && !e.hasMVar then acc
    else match e with
      | .fvar id => acc.insert id
      | .mvar _ => acc
      | .app .. =>
        if e.getAppFn.isMVar then
          -- A pending hole applied to arguments: bare fvars are context
          -- passing (unknowable use), compound arguments are values built
          -- NOW — their ingredients are genuine uses (e.g. the scrutinee
          -- of an `obtain`).
          e.getAppArgs.foldl (fun a x => if x.isFVar || x.isMVar then a else go x a) acc
        else e.getAppArgs.foldl (fun a x => go x a) (go e.getAppFn acc)
      | .lam _ t b _ => go b (go t acc)
      | .forallE _ t b _ => go b (go t acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b => go b acc
      | .proj _ _ b => go b acc
      | _ => acc

/-- Prop-typed fvars (by user name) and constants mentioned by the
assignments this tactic gave its goals. -/
def assignmentUses (mctxBefore mctxAfter : MetavarContext)
    (goalsBefore : List MVarId) : MetaM (Array String × Array String) := do
  let mut uses : Array String := #[]
  let mut consts : Array String := #[]
  let mut seenC : Std.HashSet Name := {}
  for g in goalsBefore do
    -- Only goals this very tactic closed: assigned after, not before.
    if mctxAfter.eAssignment.contains g && !mctxBefore.eAssignment.contains g then
      if let some d := mctxBefore.findDecl? g then
        let (fvars, cs) ← Meta.withMCtx mctxAfter <| Meta.withLCtx d.lctx #[] do
          let e ← instantiateMVars (mkMVar g)
          let mut fvars : Array (String × Bool) := #[]
          for fv in fvarsOutsideMVarApps e |>.toArray do
            if let some decl := d.lctx.find? fv then
              let prop ← try Meta.isProp decl.type catch _ => pure false
              fvars := fvars.push (toString decl.userName, prop)
          pure (fvars, e.getUsedConstants)
        for (n, prop) in fvars do
          if prop && !uses.contains n then
            uses := uses.push n
        for c in cs do
          if !seenC.contains c then
            seenC := seenC.insert c
            consts := consts.push (toString c)
  return (uses, consts)

/-- Walk an info tree, carrying the merged context, visiting TacticInfo. -/
partial def collectTactics (fileMap : FileMap) (acc : IO.Ref (Array TacticFacts))
    (ctx? : Option ContextInfo) (t : InfoTree) : IO Unit := do
  match t with
  | .context pctx t => collectTactics fileMap acc (pctx.mergeIntoOuter? ctx?) t
  | .node info children => do
    if let (some ctx, .ofTacticInfo ti) := (ctx?, info) then
      if let some range := ti.stx.getRange? then
        let s := fileMap.toPosition range.start
        let e := fileMap.toPosition range.stop
        let facts ← ctx.runMetaM {} do
          let binds ← newHypotheses ti.mctxBefore ti.mctxAfter ti.goalsBefore ti.goalsAfter
          let (uses, consts) ← assignmentUses ti.mctxBefore ti.mctxAfter ti.goalsBefore
          pure
            ({ kind := toString ti.stx.getKind,
               startLine := s.line, startCol := s.column, endLine := e.line, endCol := e.column,
               binds := binds, uses := uses, consts := consts } : TacticFacts)
        acc.modify (·.push facts)
    for c in children do
      collectTactics fileMap acc ctx? c
  | _ => pure ()

/-- Parse trailing `key=value` CLI args into elaboration options (the ones a
lakefile's `leanOptions` would set — `lake env lean --run` does NOT forward
them). Values parse as Nat, then Bool, else String. -/
def parseOptions (args : List String) : Options :=
  args.foldl (init := {}) fun opts a =>
    match a.splitOn "=" with
    | [k, v] =>
      let name := v.toNat?.map (opts.set k.toName ·)
      match name with
      | some o => o
      | none =>
        match v with
        | "true" => opts.set k.toName true
        | "false" => opts.set k.toName false
        | _ => opts.set k.toName v
    | _ => opts

/-- One frontend step at a time: elaborate a command, harvest its tactic
facts, then DROP its info trees. Keeping a whole monster file's trees alive
turns elaboration into a GC death march — `lake build` never retains them,
and neither should we. -/
partial def streamCommands (acc : IO.Ref (Array TacticFacts)) : Frontend.FrontendM Unit := do
  let done ← Frontend.processCommand
  let ictx ← Frontend.getInputContext
  let cmdState ← Frontend.getCommandState
  for tree in cmdState.infoState.trees do
    collectTactics ictx.fileMap acc none tree
  Frontend.setCommandState
    { cmdState with infoState := { cmdState.infoState with trees := {} } }
  unless done do
    streamCommands acc

unsafe def main (args : List String) : IO Unit := do
  let some file := args.head? | throw <| IO.userError "usage: lean --run Extract.lean <file.lean> [key=value ...]"
  let opts := parseOptions args.tail
  Lean.enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx
  let commandState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let acc ← IO.mkRef (#[] : Array TacticFacts)
  let (_, s) ← ((streamCommands acc).run { inputCtx }).run
    { commandState, parserState, cmdPos := parserState.pos }
  let tactics ← acc.get
  -- Elaboration errors mean missing facts for the affected declarations:
  -- surface the count so callers can tell complete extractions from holes.
  let errors ← s.commandState.messages.toList.filterM fun m =>
    pure (m.severity matches .error)
  IO.println
    (toJson
        (Json.mkObj
          [("file", toJson file), ("errors", toJson errors.length), ("tactics", toJson tactics)])).compress
