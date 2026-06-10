/-
  Mathlib upgrade of notes/2026-06-09-kernel-decomposition.lean (lifeos).

  Closes the residual fidelity gaps identified in the audit:

  QUICK WIN 1 (`instNonnegMonoidNNReal`): the ℝ≥0 instance of our axioms,
    previously asserted in a comment, is now a machine-checked fact.
  QUICK WIN 2 (`add_eq_zero_crosscheck`, `sum_eq_zero_iff_crosscheck`,
    `sumF_eq_zero_iff_NNReal`): independent re-derivation of the key
    lemma and main lemma from MATHLIB'S OWN canonically-ordered-monoid
    machinery — two formalizations converging (fidelity technique 6).
  QUICK WIN 3 (`extension_exists`): the "extensions off W are free"
    argument — previously informal — formalized with actual Submodules.
  QUICK WIN 4 (`matQuad_*`): the matrix layer over honest ℝ:
    f(x) = ‖Ax‖² has kernel = null space of A, and the row-split
    decomposition is exact (hence kernel-equivalent).
-/
import Mathlib

open scoped NNReal

universe u v

/- ------------------------------------------------------------------
   Definitions carried over verbatim from the core-Lean file.
   ------------------------------------------------------------------ -/

-- Same five axioms as the core file's class, but phrased as a Prop-valued
-- MIXIN over ambient Add/Zero/LE instances rather than `extends`-ing them.
-- The `extends` version creates a second Add ℝ≥0 instance path (a diamond):
-- defeq to mathlib's but not syntactically identical, so statements about
-- `a + b` silently elaborate against the wrong `+` — itself a
-- formalization-fidelity hazard (same-looking statement, different term).
class NonnegMonoid (M : Type u) [Add M] [Zero M] [LE M] : Prop where
  le_antisymm : ∀ {a b : M}, a ≤ b → b ≤ a → a = b
  zero_le : ∀ a : M, 0 ≤ a
  add_zero : ∀ a : M, a + 0 = a
  add_comm : ∀ a b : M, a + b = b + a
  add_le_add_left : ∀ {b c : M} (a : M), b ≤ c → a + b ≤ a + c

def KernelEq {W : Type v} {M : Type u} [Zero M] (f g : W → M) : Prop :=
  ∀ x : W, f x = 0 ↔ g x = 0

infix:50 " •=• " => KernelEq

def sumF {W : Type v} {M : Type u} [Add M] [Zero M] :
    List (W → M) → (W → M)
  | [] => fun _ => 0
  | g :: gs => fun x => g x + sumF gs x

/- ------------------------------------------------------------------
   QUICK WIN 1: ℝ≥0 satisfies the NonnegMonoid axioms.
   Every field is an existing mathlib theorem about NNReal — the
   instance that was previously on human trust is now checked.
   ------------------------------------------------------------------ -/

instance : NonnegMonoid ℝ≥0 where
  le_antisymm h₁ h₂ := _root_.le_antisymm h₁ h₂
  zero_le a := by first | exact _root_.zero_le a | exact _root_.zero_le'
  add_zero := _root_.add_zero
  add_comm := _root_.add_comm
  add_le_add_left a h := add_le_add le_rfl h

/- ------------------------------------------------------------------
   QUICK WIN 2: independent cross-check. Mathlib's canonically-ordered
   machinery proves the same statements without our NonnegMonoid class
   or our proofs — two formalizations of "no cancellation in ℝ≥0"
   converging on identical theorems.
   ------------------------------------------------------------------ -/

/-- Key lemma, mathlib's version: one library lemma. -/
theorem add_eq_zero_crosscheck (a b : ℝ≥0) : a + b = 0 ↔ a = 0 ∧ b = 0 :=
  add_eq_zero

/-- Main lemma for indexed families, mathlib's version: one library lemma. -/
theorem sum_eq_zero_iff_crosscheck {W ι : Type*} (s : Finset ι)
    (g : ι → W → ℝ≥0) (x : W) :
    (∑ i ∈ s, g i x) = 0 ↔ ∀ i ∈ s, g i x = 0 :=
  Finset.sum_eq_zero_iff

/-- Main lemma for our literal `sumF`, reproved against mathlib's
    `add_eq_zero` instead of our `NonnegMonoid.add_eq_zero`. -/
theorem sumF_eq_zero_iff_NNReal {W : Type v} (gs : List (W → ℝ≥0)) (x : W) :
    sumF gs x = 0 ↔ ∀ g ∈ gs, g x = 0 := by
  induction gs with
  | nil => simp [sumF]
  | cons g gs ih => simp [sumF, add_eq_zero, ih]

/- ------------------------------------------------------------------
   QUICK WIN 3: "extensions off W are free." The original problem had
   functions on a space V restricted to a subspace W; the core file
   worked with functions on W directly and the equivalence was argued
   informally. Here: every g : W → ℝ≥0 is the restriction of some
   G : V → ℝ≥0, so requiring "domains contain W" is no constraint.
   ------------------------------------------------------------------ -/

section Extension

variable {V : Type v} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)

open Classical in
/-- Extend a function on the subspace W by 0 off W. -/
noncomputable def extendBy (g : W → ℝ≥0) : V → ℝ≥0 :=
  fun x => if h : x ∈ W then g ⟨x, h⟩ else 0

theorem extendBy_agrees (g : W → ℝ≥0) (w : W) : extendBy W g ↑w = g w :=
  dif_pos w.2

/-- Every function on W extends to V agreeing on W. -/
theorem extension_exists (g : W → ℝ≥0) :
    ∃ G : V → ℝ≥0, ∀ w : W, G ↑w = g w :=
  ⟨extendBy W g, extendBy_agrees W g⟩

end Extension

/- ------------------------------------------------------------------
   QUICK WIN 4: the matrix layer, over honest ℝ.
   f(x) = ‖Ax‖² written in coordinates as the sum of squared rows.
   ------------------------------------------------------------------ -/

section MatrixLayer

open Matrix

variable {m n : ℕ}

/-- ‖Ax‖² as a quadratic form: sum of squares of the coordinates of Ax. -/
def matQuad (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (A.mulVec x i) ^ 2

/-- The kernel of x ↦ ‖Ax‖² is exactly the null space of A. (This is
    where nonnegativity enters over ℝ: a sum of squares vanishes iff
    every square does.) -/
theorem matQuad_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    matQuad A x = 0 ↔ A.mulVec x = 0 := by
  rw [matQuad, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  simp [funext_iff, pow_eq_zero_iff]

/-- … equivalently, membership in the null space as a linear-map kernel. -/
theorem matQuad_kernel_eq_nullspace (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    matQuad A x = 0 ↔ x ∈ LinearMap.ker A.mulVecLin := by
  rw [matQuad_eq_zero_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- ROW SPLIT, exact form: choosing any set S of rows splits ‖Ax‖² into
    two nonneg quadratic forms summing to it pointwise — the canonical
    nontrivial n = 2 decomposition from the conversation. -/
theorem matQuad_row_split (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m))
    (x : Fin n → ℝ) :
    matQuad A x
      = (∑ i ∈ S, (A.mulVec x i) ^ 2) + (∑ i ∈ Sᶜ, (A.mulVec x i) ^ 2) :=
  (Finset.sum_add_sum_compl S _).symm

/-- Hence the row-split pair is a solution in the •=• sense (exact
    equality implies kernel equivalence). -/
theorem matQuad_kernelEq_split (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) :
    matQuad A •=• sumF [fun x => ∑ i ∈ S, (A.mulVec x i) ^ 2,
                        fun x => ∑ i ∈ Sᶜ, (A.mulVec x i) ^ 2] := by
  intro x
  change matQuad A x = 0
      ↔ (∑ i ∈ S, (A.mulVec x i) ^ 2) + ((∑ i ∈ Sᶜ, (A.mulVec x i) ^ 2) + 0) = 0
  rw [_root_.add_zero, ← matQuad_row_split]

end MatrixLayer

-- Audit trail: no `sorry`, standard foundations only.
#print axioms add_eq_zero_crosscheck
#print axioms sum_eq_zero_iff_crosscheck
#print axioms sumF_eq_zero_iff_NNReal
#print axioms extension_exists
#print axioms matQuad_eq_zero_iff
#print axioms matQuad_kernel_eq_nullspace
#print axioms matQuad_row_split
#print axioms matQuad_kernelEq_split
