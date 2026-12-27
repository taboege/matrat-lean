module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Probability fields of finite conditional independence structures

## 1. Finite joint distributions

We represent a joint distribution by a table. A row `u` has probability
`p u` and entries `X i u` in the columns indexed by `i`. We list only rows
of positive probability. All omitted outcomes have probability zero.
The variables may take values in different finite subsets of a common
alphabet `A`. There is no bound on the sizes of these subsets.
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

/-- The condition `separate` says that no two rows have the same joint outcome. -/
structure Law (I : Type) extends Sample where
  A : Type
  X : I → Ω → A
  separate : ∀ u v, (∀ i, X i u = X i v) → u = v

variable {I : Type} (L : Law I)

/-- The probability of an event is the sum of the probabilities of its rows. -/
def Law.prob (E : Set L.Ω) : ℝ := by
  classical
  exact ∑ u, if u ∈ E then L.p u else 0

/-!
## 2. Probability fields and binary distributions

Since the rows are distinct, their weights are exactly the nonzero joint
probabilities. They generate the smallest subfield of ℝ containing them,
which contains ℚ automatically.
-/

def Law.field : Subfield ℝ := Subfield.closure (Set.range L.p)

/-- Each variable takes at most two values. Constant variables are allowed. -/
def Law.binary : Prop :=
  ∀ i, ∃ a b, ∀ u, L.X i u = a ∨ L.X i u = b

/-!
## 3. Conditional independence and functional dependence

A conditional independence statement specifies three sets of variables.
We fix a value of each tuple and write A, B and C for the events that
the left, right and conditioning tuples take these values. We require

  P(A ∩ B ∩ C) P(C) = P(A ∩ C) P(B ∩ C).

This identity also holds when P(C) = 0. The sets of variables may overlap,
so we quantify the three tuple values independently.
-/

structure CI (I : Type) where
  left : Set I
  right : Set I
  given : Set I

/-- The entries of row `u` in the columns belonging to `s`. -/
def Law.tuple (s : Set I) (u : L.Ω) : s → L.A := fun i => L.X i u

def Law.holds (c : CI I) : Prop :=
  ∀ (a : c.left → L.A) (b : c.right → L.A) (z : c.given → L.A),
    let A := {u | L.tuple c.left u = a}
    let B := {u | L.tuple c.right u = b}
    let C := {u | L.tuple c.given u = z}
    L.prob (A ∩ B ∩ C) * L.prob C = L.prob (A ∩ C) * L.prob (B ∩ C)

/-- An elementary statement has one variable on each side outside the
conditioning set. We allow i = j. In this case each conditional probability
of a value of that variable satisfies p² = p, so the conditioning tuple
determines the variable. -/
def CI.elementary (c : CI I) : Prop :=
  ∃ i j, c.left = {i} ∧ c.right = {j} ∧ i ∉ c.given ∧ j ∉ c.given

/-!
## 4. Implications and counterexamples

The premises are the statements in Γ. The single conclusion says that
variable n is independent of itself without conditioning, equivalently
that it is constant. A counterexample satisfies Γ and violates the conclusion.
-/

def Law.counterexample (Γ : Set (CI I)) (n : I) : Prop :=
  (∀ c ∈ Γ, L.holds c) ∧ ¬ L.holds ⟨{n}, {n}, ∅⟩

/-!
## 5. Main theorems

For each real algebraic number α we choose one finite implication before
quantifying over real subfields K. A counterexample over K is a law whose
probability field is contained in K. Its variables may have arbitrary finite
alphabets. The two proofs are supplied separately in `Solution.lean`.
-/

/-- A counterexample over K exists exactly when α belongs to K. In particular
the field of every counterexample contains α. A binary counterexample attains
the least possible field ℚ(α). -/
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
