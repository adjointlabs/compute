# compute

Scratch repository for batch jobs on public-repo GitHub Actions runners
(standard runners are free for public repositories).

## Jobs

- `extract-rh.yml` — runs the Sidecar fact extractor (`Extract.lean`, an
  elaboration-facts dump for Lean 4 files) over heavy files of the
  [Riemann Hypothesis Lean proof](https://github.com/leanprover-community/riemann-hypothesis),
  one runner per file (`rh/files.json`). Each job fetches the proof's build
  caches, elaborates its file with the proof's own lakefile options, and
  uploads the tactic facts JSON as an artifact.
