/-
  Kernel-equivalent decomposition of nonnegative-valued functions.

  Formalizes the claims from the 2026-06-09 conversation:

  Setup: functions f, g : W → M where M is the codomain (informally ℝ≥0).
  The weak equivalence  f •=• g  means  Ker f = Ker g  (same zero set on W).

  The proof of the informal claims used exactly ONE property of ℝ≥0 beyond
  it being a commutative monoid: addition cannot cancel, i.e. a + b = 0
  forces a = 0 and b = 0. We derive that from order axioms (0 is a least
  element, + is monotone) rather than assuming it, so the mathematical
  content is actually proved, not postulated. ℝ≥0 satisfies these axioms;
  ℕ is given as a concrete instance to show they are consistent.

  Main results:
  * `add_eq_zero`            — no cancellation: a + b = 0 ↔ a = 0 ∧ b = 0
  * `sumF_eq_zero_iff`       — Ker(Σ gᵢ) = ⋂ Ker(gᵢ)  (pointwise form)
  * `decomposition_criterion`— f •=• Σ gᵢ  ↔  Ker f = ⋂ Ker gᵢ
                               (the necessary-and-sufficient characterization)
  * `kernelEq_refl/symm/trans` — •=• is an equivalence relation
  * `exists_two_decomposition` — solvability with n = 2 for every f
  * `weak_equiv_not_equality`  — a witness that •=• is strictly weaker
                                 than pointwise equality
-/

universe u v

/-- A codomain in which the no-cancellation argument goes through:
    a partially-ordered commutative monoid where 0 is a least element and
    addition is monotone. ℝ≥0 (and ℕ, ℚ≥0, etc.) satisfy all fields. -/
class NonnegMonoid (M : Type u) extends Add M, Zero M, LE M where
  le_antisymm : ∀ {a b : M}, a ≤ b → b ≤ a → a = b
  zero_le : ∀ a : M, 0 ≤ a
  add_zero : ∀ a : M, a + 0 = a
  add_comm : ∀ a b : M, a + b = b + a
  add_le_add_left : ∀ {b c : M} (a : M), b ≤ c → a + b ≤ a + c

namespace NonnegMonoid

variable {M : Type u} [NonnegMonoid M]

/-- KEY LEMMA (no cancellation): in a nonneg codomain a sum is zero iff
    both summands are. This is the single fact that makes the whole
    problem collapse. -/
theorem add_eq_zero (a b : M) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by
      have h1 : a + 0 ≤ a + b := add_le_add_left a (zero_le b)
      rw [add_zero, h] at h1
      exact le_antisymm h1 (zero_le a)
    have hb : b = 0 := by
      have h1 : b + 0 ≤ b + a := add_le_add_left b (zero_le a)
      rw [add_zero, add_comm b a, h] at h1
      exact le_antisymm h1 (zero_le b)
    exact ⟨ha, hb⟩
  · intro ⟨ha, hb⟩
    rw [ha, hb]
    exact add_zero 0

end NonnegMonoid

open NonnegMonoid

variable {W : Type v} {M : Type u} [NonnegMonoid M]

/-- The weak equivalence from the conversation:
    f •=• g  iff  f and g have the same kernel (zero set) on W. -/
def KernelEq (f g : W → M) : Prop := ∀ x : W, f x = 0 ↔ g x = 0

infix:50 " •=• " => KernelEq

/-- •=• is reflexive. -/
theorem kernelEq_refl (f : W → M) : f •=• f := fun _ => Iff.rfl

/-- •=• is symmetric. -/
theorem kernelEq_symm {f g : W → M} (h : f •=• g) : g •=• f :=
  fun x => (h x).symm

/-- •=• is transitive. -/
theorem kernelEq_trans {f g h : W → M} (h1 : f •=• g) (h2 : g •=• h) :
    f •=• h := fun x => (h1 x).trans (h2 x)

/-- Pointwise sum of a finite list of functions g⁽¹⁾, …, g⁽ⁿ⁾. -/
def sumF : List (W → M) → (W → M)
  | [] => fun _ => 0
  | g :: gs => fun x => g x + sumF gs x

/-- MAIN LEMMA: the kernel of a finite sum is the intersection of the
    kernels — (Σᵢ gᵢ)(x) = 0 iff every gᵢ(x) = 0. Stated pointwise;
    "x ∈ ⋂ᵢ Ker gᵢ" is the right-hand side. -/
theorem sumF_eq_zero_iff (gs : List (W → M)) (x : W) :
    sumF gs x = 0 ↔ ∀ g ∈ gs, g x = 0 := by
  induction gs with
  | nil =>
    exact ⟨fun _ g hg => (nomatch hg), fun _ => rfl⟩
  | cons g gs ih =>
    constructor
    · intro h g' hg'
      have hz := (add_eq_zero (g x) (sumF gs x)).mp h
      cases hg' with
      | head => exact hz.1
      | tail _ hmem => exact (ih.mp hz.2) g' hmem
    · intro h
      apply (add_eq_zero (g x) (sumF gs x)).mpr
      exact ⟨h g (List.Mem.head gs),
             ih.mpr fun g' hmem => h g' (List.Mem.tail g hmem)⟩

/-- MAIN THEOREM (necessary and sufficient): f •=• g⁽¹⁾ + ⋯ + g⁽ⁿ⁾ holds
    iff the common zero set of the gᵢ on W is exactly the kernel of f.
    This is the complete characterization of all solutions. -/
theorem decomposition_criterion (f : W → M) (gs : List (W → M)) :
    f •=• sumF gs ↔ ∀ x : W, (f x = 0 ↔ ∀ g ∈ gs, g x = 0) := by
  constructor
  · intro h x; exact (h x).trans (sumF_eq_zero_iff gs x)
  · intro h x; exact (h x).trans (sumF_eq_zero_iff gs x).symm

/-- SOLVABILITY with n = 2: for every f there exist g⁽¹⁾, g⁽²⁾ with
    f •=• g⁽¹⁾ + g⁽²⁾ (the trivial solution g⁽¹⁾ = f, g⁽²⁾ = 0). -/
theorem exists_two_decomposition (f : W → M) :
    ∃ g₁ g₂ : W → M, f •=• sumF [g₁, g₂] := by
  refine ⟨f, fun _ => 0, fun x => ?_⟩
  show f x = 0 ↔ f x + (0 + 0) = 0
  rw [add_zero, add_zero]

/- ----------------------------------------------------------------------
   Consistency: the axioms are satisfied by a real codomain.
   (ℕ here, since core Lean has no ℝ; ℝ≥0 satisfies the same five axioms
   for the same elementary reasons — antisymmetry of ≤, 0 ≤ a,
   a + 0 = a, commutativity, monotonicity of +.)
   ---------------------------------------------------------------------- -/

instance : NonnegMonoid Nat where
  le_antisymm := Nat.le_antisymm
  zero_le := Nat.zero_le
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  add_le_add_left := fun a h => Nat.add_le_add_left h a

/-- WITNESS that •=• is strictly weaker than equality: on W = ℕ × ℕ,
    f(a,b) = 2a + b is kernel-equivalent to g₁ + g₂ with g₁(a,b) = a,
    g₂(a,b) = b (all three vanish only at (0,0)) … -/
theorem weak_equiv_example :
    (fun p : Nat × Nat => 2 * p.1 + p.2) •=•
      sumF [fun p : Nat × Nat => p.1, fun p : Nat × Nat => p.2] := by
  intro ⟨a, b⟩
  show 2 * a + b = 0 ↔ a + (b + 0) = 0
  omega

/-- … yet f ≠ g₁ + g₂ pointwise (they differ at (1,0)). -/
theorem weak_equiv_not_equality :
    (fun p : Nat × Nat => 2 * p.1 + p.2) ≠
      sumF [fun p : Nat × Nat => p.1, fun p : Nat × Nat => p.2] := by
  intro h
  have := congrFun h (1, 0)
  simp [sumF] at this

/- ----------------------------------------------------------------------
   FIDELITY CHECKS — the kernel can't verify that the formal statements
   mean what we informally intended, but we can make the definitions
   maximally transparent and test them against independent expectations.
   ---------------------------------------------------------------------- -/

-- (F1) Definitional transparency: •=• is BY DEFINITION "same zero set",
-- nothing more. `Iff.rfl`/`rfl` proofs certify these are literal
-- unfoldings, not consequences — so reading this line IS reading the
-- definition.
example (f g : W → M) : (f •=• g) ↔ ∀ x, (f x = 0 ↔ g x = 0) := Iff.rfl

-- (F2) The sum really is the pointwise sum (note the harmless trailing
-- `+ 0` from the list fold — visible here, hidden nowhere):
example (g₁ g₂ : W → M) (x : W) : sumF [g₁, g₂] x = g₁ x + (g₂ x + 0) := rfl

-- (F3) Non-vacuity of the codomain axioms: a model exists (ℕ above), so
-- the theorems aren't true merely because `NonnegMonoid` is impossible.
example : NonnegMonoid Nat := inferInstance

-- (F4) Independent concrete check: on W = ℕ×ℕ, f(a,b) = a + b has kernel
-- {(0,0)} — computed by hand — and the formal kernel agrees, in both a
-- membership and a non-membership instance:
example : (fun p : Nat × Nat => p.1 + p.2) (0, 0) = 0 := rfl
example : (fun p : Nat × Nat => p.1 + p.2) (1, 2) ≠ 0 := by decide

-- (F5) Sanity theorem in the negative direction: •=• must NOT collapse
-- to pointwise equality (else we formalized the wrong relation). The
-- witness pair `weak_equiv_example` / `weak_equiv_not_equality` above
-- certifies exactly that.

-- Audit trail: confirm nothing was assumed beyond Lean's standard
-- foundational axioms (propext / funext machinery). No `sorry` anywhere.
#print axioms NonnegMonoid.add_eq_zero
#print axioms sumF_eq_zero_iff
#print axioms decomposition_criterion
#print axioms exists_two_decomposition
#print axioms weak_equiv_example
#print axioms weak_equiv_not_equality
