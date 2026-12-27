module

public import Matrat.Assembly
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Proofs of the two theorems in `Challenge.lean`

`Challenge.lean` contains both statements and all their project-specific
definitions in one file. In particular, it defines conditional independence
by an identity of event probabilities. `Law.holds_iff_factorization` proves
the equivalent expectation criterion used in the proofs below.
-/

@[expose] public section
noncomputable section
namespace Matrat

/-- A counterexample over K exists exactly when α belongs to K. In particular
the field of every counterexample contains α. A binary counterexample attains
the least possible field ℚ(α). -/
theorem universality (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (n : I), Γ.Finite ∧
      (∀ c ∈ Γ, c.elementary) ∧
      (∀ K : Subfield ℝ, (∃ L : Law I, L.counterexample Γ n ∧ L.field ≤ K) ↔ α ∈ K) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ n ∧ L.field = Subfield.closure {α} := by
  obtain ⟨I, fin, Γ, i, elementary, force, L, binary, witness, over⟩ := assemble α h
  -- Applying the lower bound to the binary witness gives equality.
  have field_eq : L.field = Subfield.closure {α} :=
    le_antisymm over (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (force L witness)))
  refine ⟨I, fin, Γ, i, Γ.toFinite, elementary, ?_, L, binary, witness, field_eq⟩
  intro K
  constructor
  · rintro ⟨M, hM, sub⟩
    exact sub (force M hM)
  · intro hK
    refine ⟨L, witness, ?_⟩
    rw [field_eq, Subfield.closure_le, Set.singleton_subset_iff]
    exact hK

/-- For some binary law, no law with rational joint probabilities has exactly
the same elementary CI statements (the same semimatroid). The competing
variables may have arbitrary finite alphabets. -/
theorem irrational :
    ∃ (I : Type) (_ : Finite I) (L : Law I), L.binary ∧
      ∀ M : Law I, (∀ c : CI I, c.elementary → (L.holds c ↔ M.holds c)) →
        ¬ ∀ u, ∃ q : ℚ, M.p u = q := by
  have h : IsAlgebraic ℚ (Real.sqrt 2) := by
    open Polynomial in
      refine ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero (by decide) _, ?_⟩
    simp [Real.sq_sqrt]
  obtain ⟨I, fin, Γ, i, _, elementary, criterion, L, binary, witness, _⟩ := universality _ h
  refine ⟨I, fin, L, binary, ?_⟩
  intro M same rat
  -- The premises and the failed conclusion are all elementary.
  have conclusion : (CI.mk {i} {i} ∅).elementary := ⟨i, i, rfl, rfl, by simp, by simp⟩
  have counterexample : M.counterexample Γ i :=
    ⟨fun c hc => (same c (elementary c hc)).mp (witness.1 c hc),
      fun proved => witness.2 ((same _ conclusion).mpr proved)⟩
  let K := (Rat.castHom ℝ).fieldRange
  have sub : M.field ≤ K := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨u, rfl⟩
    obtain ⟨q, eq⟩ := rat u
    exact RingHom.mem_fieldRange.mpr ⟨q, eq.symm⟩
  have mem : Real.sqrt 2 ∈ K := (criterion K).mp ⟨M, counterexample, sub⟩
  exact irrational_sqrt_two (RingHom.mem_fieldRange.mp mem)

end Matrat
