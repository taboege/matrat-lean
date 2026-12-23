module

public import Matrat.Assembly
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace Matrat

/-- One implication works for every real subfield, with an optimal binary witness. -/
theorem universality (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (n : I), Γ.Finite ∧
      (∀ K : Subfield ℝ, (∃ L : Law I, L.counterexample Γ n ∧ L.field ≤ K) ↔ α ∈ K) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ n ∧ L.field = Subfield.closure {α} := by
  obtain ⟨I, f, Γ, i, force, L, b, e, w⟩ := assemble α h
  have eq : L.field = Subfield.closure {α} :=
    le_antisymm w (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (force L e)))
  refine ⟨I, f, Γ, i, Γ.toFinite, ?_, L, b, e, eq⟩
  intro K
  constructor
  · rintro ⟨M, hM, sub⟩
    exact sub (force M hM)
  · intro hK
    exact ⟨L, e, w.trans (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hK))⟩

/-- Some binary CI structure has no realization with rational elementary probabilities. -/
theorem irrational :
    ∃ (I : Type) (_ : Finite I) (L : Law I), L.binary ∧
      ∀ M : Law I, (∀ c, L.holds c ↔ M.holds c) →
        ¬ ∀ u, ∃ q : ℚ, M.p u = q := by
  have h : IsAlgebraic ℚ (Real.sqrt 2) := by
    open Polynomial in
      refine ⟨X^2 - C 2, X_pow_sub_C_ne_zero (by decide) _, ?_⟩
    simp [Real.sq_sqrt]
  obtain ⟨I, f, Γ, i, _, test, L, b, e, _⟩ := universality _ h
  refine ⟨I, f, L, b, ?_⟩
  intro M same rat
  have hm : M.counterexample Γ i :=
    ⟨fun c hc => (same c).mp (e.1 c hc), fun k => e.2 ((same _).mpr k)⟩
  let K := (Rat.castHom ℝ).fieldRange
  have sub : M.field ≤ K := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨u, rfl⟩
    obtain ⟨q, eq⟩ := rat u
    exact RingHom.mem_fieldRange.mpr ⟨q, eq.symm⟩
  exact irrational_sqrt_two (RingHom.mem_fieldRange.mp ((test K).mp ⟨M, hm, sub⟩))

end Matrat
