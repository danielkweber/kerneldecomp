# kerneldecomp

Lean 4 + mathlib project formally verifying a kernel-equivalent decomposition of nonnegative-valued functions. See `README.md` for the math and full run instructions.

## Build

- Toolchain: Lean v4.30.0 (pinned in `lean-toolchain`), mathlib pinned in `lake-manifest.json`.
- `lake exe cache get` — fetch prebuilt mathlib binaries (run after a fresh clone; re-run if it reports corruption).
- `lake build` — checks the mathlib proof (the library root imports `Kerneldecomp/KernelDecomposition.lean`).
- `lean Standalone.lean` — checks the zero-dependency core-Lean version (no mathlib needed).
- Verification = build passes AND no `sorryAx` in the `#print axioms` output lines.

## Contents

- `Standalone.lean` — self-contained core-Lean proof, zero dependencies.
- `Kerneldecomp/KernelDecomposition.lean` — mathlib version: ℝ≥0 instance, mathlib cross-checks, Submodule extension lemma, matrix layer (‖Ax‖² kernel = null space, exact row-split).

## Gotchas

- **Instance diamond**: a `class … extends Add M` registers a second `Add` path; statements about `a + b` then silently elaborate against the wrong (defeq but non-syntactic) `+` and library lemmas stop applying. Fix: make the class a Prop-valued mixin over ambient `[Add M] [Zero M] [LE M]` instances (mathlib style). This is why the mathlib version uses a mixin and the standalone uses `extends`.
- **`lake exe cache get` corruption**: can fail on a subset of files — just re-run it.
