# kerneldecomp

A small, machine-checked **Lean 4** formalization of a kernel-equivalent decomposition result.

## The problem

Let `f : W → M` be a function whose codomain `M` has **nonnegative values** (think `ℝ≥0`). Say two functions are *kernel-equivalent*, written `f •=• g`, when they vanish in exactly the same places:

```
f •=• g   ⇔   ∀ x,  f x = 0 ↔ g x = 0
```

**Question.** Given `f`, can we always find `g⁽¹⁾, …, g⁽ⁿ⁾` (with `n ≥ 2`) whose sum is kernel-equivalent to `f`, i.e. `f •=• g⁽¹⁾ + ⋯ + g⁽ⁿ⁾`? And what *exactly* are all such decompositions?

**Answer.** Yes, always (and `n = 2` already suffices). The whole thing turns on one fact about a nonnegative codomain: **addition cannot cancel** — `a + b = 0` forces `a = 0` *and* `b = 0`. So a finite sum vanishes iff every summand does, which means

```
f •=• Σ gᵢ   ⇔   the common zero set of the gᵢ equals the zero set of f.
```

That is the complete characterization. The "no cancellation" fact is *derived* from order axioms (0 is least, `+` is monotone), not assumed — so the mathematical content is genuinely proved.

## What's in here

Two independent formalizations of the same result:

| File | Dependencies | What it adds |
|------|--------------|--------------|
| [`Standalone.lean`](Standalone.lean) | **none** — core Lean 4 only | The full result, self-contained. Abstracts "nonnegative codomain" into a 5-axiom `NonnegMonoid` class, proves the no-cancellation lemma, the kernel-of-a-sum lemma, the necessary-and-sufficient `decomposition_criterion`, that `•=•` is an equivalence relation, `n = 2` solvability, and a witness that `•=•` is strictly weaker than equality. Instantiates `ℕ` as a consistency model and includes explicit fidelity checks. |
| [`Kerneldecomp/KernelDecomposition.lean`](Kerneldecomp/KernelDecomposition.lean) | **mathlib** | Upgrades the above over real machinery: the `ℝ≥0` instance is machine-checked; an independent cross-check re-derives the key lemmas from mathlib's own canonically-ordered-monoid library (two formalizations converging); a `Submodule` extension lemma ("extensions off the subspace are free"); and a **matrix layer** over honest `ℝ` — `f(x) = ‖Ax‖²` has kernel = null space of `A`, and splitting the rows gives an exact `n = 2` decomposition. |

Every theorem ends with a `#print axioms` line as an audit trail. There is **no `sorry`** anywhere — the kernel checks all proofs.

## How to run

### 0. Install Lean (one time)

You need [`elan`](https://github.com/leanprover/elan), the Lean toolchain manager (it's to Lean what `nvm`/`rustup` are to Node/Rust). It reads `lean-toolchain` in this repo and auto-installs the pinned version (Lean `v4.30.0`):

```bash
# macOS (Homebrew)
brew install elan-init

# or, any platform (official installer)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

### 1. The standalone proof — instant, zero dependencies

This is the quickest way to see it check. No mathlib, no download:

```bash
lean Standalone.lean
```

**Silence (exit 0) means success** — every proof was verified by the kernel. The only output you'll see is the `#print axioms` audit trail. For the standalone file most of the core theorems lean on *nothing at all*:

```
'NonnegMonoid.add_eq_zero' does not depend on any axioms
'decomposition_criterion' does not depend on any axioms
'weak_equiv_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

"Does not depend on any axioms" is the strongest possible result; `[propext, Classical.choice, Quot.sound]` are Lean's standard foundational axioms — also exactly what you want. If any line said `sorryAx`, a proof would be incomplete (none do).

### 2. The full mathlib proof

This one depends on [mathlib](https://github.com/leanprover-community/mathlib4). Fetch the **prebuilt** cache first so you don't compile mathlib from source (which takes hours):

```bash
lake exe cache get      # downloads prebuilt mathlib (~2 GB, a few minutes; re-run if it reports corruption)
lake build              # checks the proof — "Build completed successfully" = verified
```

`lake build` builds the library root, which imports `Kerneldecomp/KernelDecomposition.lean`, so the proof is checked as part of the build. To check just that file and see its axiom audit:

```bash
lake env lean Kerneldecomp/KernelDecomposition.lean
```

## Continuous verification

The [CI workflow](.github/workflows/lean_action_ci.yml) re-runs both checks on every push — it builds the mathlib proof on a clean machine (fetching the mathlib cache automatically) and checks the standalone file. A green check means both proofs verify from scratch.

## Toolchain

- Lean `v4.30.0` (pinned in `lean-toolchain`)
- mathlib `v4.30.0` (pinned in `lake-manifest.json`)
