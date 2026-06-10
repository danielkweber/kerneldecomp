# kerneldecomp

Scratch Lean 4 + mathlib project for formally verifying math questions (started 2026-06-09 with the kernel-equivalent decomposition problem — see `lifeos/tasks/completed/kernel-equivalent-decomposition.md` for the math and session context).

## Build

- Toolchain: Lean v4.30.0 (pinned in `lean-toolchain`), mathlib pinned in `lake-manifest.json`.
- `lake exe cache get` — fetch prebuilt mathlib binaries (run after fresh clone or mathlib bump; re-run if it reports corruption).
- `lake build Kerneldecomp.KernelDecomposition` — check the main proof file.
- Verification = build passes AND no `sorryAx` in the `#print axioms` output lines.

## Contents

- `Kerneldecomp/KernelDecomposition.lean` — kernel-equivalent decomposition of nonnegative-valued functions: ℝ≥0 instance, mathlib cross-checks, Submodule extension lemma, matrix layer (‖Ax‖² kernel = null space, exact row-split). Companion zero-dependency core-Lean version lives at `lifeos/notes/2026-06-09-kernel-decomposition.lean`.

Lean workflow gotchas (instance diamonds, cache corruption, etc.): see `~/.claude/skills/lean/SKILL.md`.
