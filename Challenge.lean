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
probabilities. The alphabet is unrestricted. Only finitely many values
occur, and different variables may use different subsets of the alphabet.
-/

@[expose] public section
noncomputable section
namespace Matrat

/-- A finite probability space with one row for each point of its support. -/
structure Sample where
  Ω : Type
  [finite : Fintype Ω]
  p : Ω → ℝ
  pos : ∀ u, 0 < p u
  total : ∑ u, p u = 1

attribute [instance] Sample.finite

/-- The variables indexed by `I` separate the rows, so no joint outcome occurs twice. -/
structure Law (I : Type) extends Sample where
  A : Type
  X : I → Ω → A
  separate : ∀ u v, (∀ i, X i u = X i v) → u = v

variable {I : Type} (L : Law I)

/-- Each variable takes at most two values. Constant variables are allowed. -/
def Law.binary : Prop :=
  ∀ i, ∃ a b, ∀ u, L.X i u = a ∨ L.X i u = b

/-- The smallest real subfield containing all joint probabilities, hence also ℚ. -/
def Law.field : Subfield ℝ := Subfield.closure (Set.range L.p)

/-- Conditional independence of the left and right tuples given the third tuple.
The three sets of indices may overlap. -/
structure CI (I : Type) where
  left : Set I
  right : Set I
  given : Set I

/-- Both sides are singletons outside the conditioning set. For i = j the statement
says that the conditioning tuple determines variable i. -/
def CI.elementary (c : CI I) : Prop :=
  ∃ i j, c.left = {i} ∧ c.right = {j} ∧ i ∉ c.given ∧ j ∉ c.given

def Law.agree (s : Set I) (u v : L.Ω) : Prop := ∀ i ∈ s, L.X i u = L.X i v

/-- The value of f is determined by the variables in s. -/
def Law.depends (s : Set I) (f : L.Ω → ℝ) : Prop :=
  ∀ u v, L.agree s u v → f u = f v

/-- Unnormalized expectation on the conditioning fiber through u. -/
def Law.onFiber (s : Set I) (u : L.Ω) (f : L.Ω → ℝ) : ℝ := by
  classical
  exact ∑ v, if L.agree s u v then L.p v * f v else 0

/-- For each conditioning value of positive probability, the conditional expectation
of the product factors for all functions of the two tuples. Multiplying through
by the squared mass of the conditioning fiber removes the denominators. -/
def Law.holds (c : CI I) : Prop :=
  ∀ f g, L.depends c.left f → L.depends c.right g → ∀ u,
    L.onFiber c.given u (fun v => f v * g v) * L.onFiber c.given u (fun _ => 1) =
      L.onFiber c.given u f * L.onFiber c.given u g

/-- A counterexample satisfies all premises and makes variable n nonconstant.
The sole conclusion asserts independence of this variable from itself. -/
def Law.counterexample (Γ : Set (CI I)) (n : I) : Prop :=
  (∀ c ∈ Γ, L.holds c) ∧ ¬ L.holds ⟨{n}, {n}, ∅⟩

/-- The same implication works for every real subfield K. Taking K to be the
field of any counterexample shows that this field contains α. A binary
counterexample attains equality with ℚ(α). -/
theorem universality (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (n : I), Γ.Finite ∧
      (∀ c ∈ Γ, c.elementary) ∧
      (∀ K : Subfield ℝ, (∃ L : Law I, L.counterexample Γ n ∧ L.field ≤ K) ↔ α ∈ K) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ n ∧ L.field = Subfield.closure {α} := by
  sorry

/-- For some binary law, no law with rational joint probabilities has exactly
the same elementary CI statements (the same semimatroid). The competing
variables may have arbitrary finite alphabets. -/
theorem irrational :
    ∃ (I : Type) (_ : Finite I) (L : Law I), L.binary ∧
      ∀ M : Law I, (∀ c : CI I, c.elementary → (L.holds c ↔ M.holds c)) →
        ¬ ∀ u, ∃ q : ℚ, M.p u = q := by
  sorry

end Matrat
