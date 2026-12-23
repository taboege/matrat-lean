module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Finite conditional independence

A sample lists the support, so all its weights are positive. In a joint law
each row is distinct. Thus the weights are precisely the nonzero elementary
probabilities. Only finitely many values of the common alphabet occur.
-/

@[expose] public section
noncomputable section
namespace Matrat

structure Sample where
  Ω : Type
  [finite : Fintype Ω]
  p : Ω → ℝ
  pos : ∀ u, 0 < p u
  total : ∑ u, p u = 1

attribute [instance] Sample.finite

structure Law (I : Type) extends Sample where
  A : Type
  X : I → Ω → A
  separate : ∀ u v, (∀ i, X i u = X i v) → u = v

variable {I : Type} (L : Law I)

def Law.binary : Prop :=
  ∀ i, ∃ a b, ∀ u, L.X i u = a ∨ L.X i u = b

def Law.field : Subfield ℝ := Subfield.closure (Set.range L.p)

/-- The three sets of indices need not be disjoint. -/
structure CI (I : Type) where
  left : Set I
  right : Set I
  given : Set I

def Law.agree (s : Set I) (u v : L.Ω) : Prop := ∀ i ∈ s, L.X i u = L.X i v

def Law.depends (s : Set I) (f : L.Ω → ℝ) : Prop :=
  ∀ u v, L.agree s u v → f u = f v

/-- Unnormalized expectation on the conditioning fiber through u. -/
def Law.onFiber (s : Set I) (u : L.Ω) (f : L.Ω → ℝ) : ℝ := by
  classical
  exact ∑ v, if L.agree s u v then L.p v * f v else 0

/-- Conditional factorization for all real functions of the two tuples. -/
def Law.holds (c : CI I) : Prop :=
  ∀ f g, L.depends c.left f → L.depends c.right g → ∀ u,
    L.onFiber c.given u (fun v => f v * g v) * L.onFiber c.given u (fun _ => 1) =
      L.onFiber c.given u f * L.onFiber c.given u g

/-- The sole conclusion asserts that variable n is constant. -/
def Law.counterexample (Γ : Set (CI I)) (n : I) : Prop :=
  (∀ c ∈ Γ, L.holds c) ∧ ¬ L.holds ⟨{n}, {n}, ∅⟩

/-- One implication works for every real subfield, with an optimal binary witness. -/
theorem universality (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (n : I), Γ.Finite ∧
      (∀ K : Subfield ℝ, (∃ L : Law I, L.counterexample Γ n ∧ L.field ≤ K) ↔ α ∈ K) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ n ∧ L.field = Subfield.closure {α} := by
  sorry

/-- Some binary CI structure has no realization with rational elementary probabilities. -/
theorem irrational :
    ∃ (I : Type) (_ : Finite I) (L : Law I), L.binary ∧
      ∀ M : Law I, (∀ c, L.holds c ↔ M.holds c) →
        ¬ ∀ u, ∃ q : ℚ, M.p u = q := by
  sorry

end Matrat
