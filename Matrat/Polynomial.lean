import Matrat.Circuit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Rational affine isolation of a real root and its binary polynomial test. -/

noncomputable section
namespace Matrat
open Polynomial

theorem Scaled.eval {K : Subfield ℝ} {β : ℝ} {p : ℝ → ℝ} (h : Scaled K β p) (q : ℚ[X]) :
    Scaled K β (fun t => aeval (p t) q) := by
  induction q using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact Scaled.rat a
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, map_mul, aeval_X] at *
    exact ih.mul h

theorem isolate (α : ℝ) (s : Set ℝ) (h : s.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, α - δ < x → x < α + δ → x = α := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert y s _ _ ih =>
    obtain ⟨δ, pos, k⟩ := ih
    by_cases e : y = α
    · subst y
      exact ⟨δ, pos, by simpa using k⟩
    refine ⟨min δ |y - α|, lt_min pos (abs_pos.mpr (sub_ne_zero.mpr e)), ?_⟩
    intro x hx l r
    rcases Set.mem_insert_iff.mp hx with p | p
    · subst x
      have a := min_le_right δ |y - α|
      rcases le_total y α with q | q
      · rw [abs_of_nonpos (sub_nonpos.mpr q)] at a l r
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr q)] at a l r
        linarith
    · have a := min_le_left δ |y - α|
      exact k x p (by linarith) (by linarith)

/-- After a rational change of coordinates the only admissible root is β.
The sign of the input is fixed by the action of the constant bit 1. -/
theorem test (α : ℝ) (h : IsAlgebraic ℚ α) :
    let K := Subfield.closure {α}
    ∃ (β : ℝ) (p : ℝ → ℝ), (-1 < β ∧ β < 1) ∧ β ∈ K ∧
      Computes K β p ∧ p β = 0 ∧
      ∀ r : ℝ, (-1 < r ∧ r < 1) → p r = 0 → ∀ L : Subfield ℝ, r ∈ L → α ∈ L := by
  intro K
  obtain ⟨q, nq, hq⟩ := h
  have nz : q.map (algebraMap ℚ ℝ) ≠ 0 := by
    intro e
    apply nq
    exact Polynomial.map_injective _ (algebraMap ℚ ℝ).injective (by rw [e, Polynomial.map_zero])
  obtain ⟨δ, pos, unique⟩ := isolate α _ (finite_setOfPred_isRoot nz)
  obtain ⟨b, hb, small⟩ := exists_rat_btwn (show 0 < δ/2 by linarith)
  obtain ⟨a, ha, upper⟩ := exists_rat_btwn (show α - (b : ℝ) < α by linarith)
  let β := (α - (a : ℝ)) / (b : ℝ)
  have bounds : -1 < β ∧ β < 1 := by
    exact ⟨(lt_div_iff₀ hb).mpr (by linarith), (div_lt_iff₀ hb).mpr (by linarith)⟩
  have mem : β ∈ K := K.div_mem
    (K.sub_mem (Subfield.subset_closure (Set.mem_singleton α)) (SubfieldClass.ratCast_mem _ a))
    (SubfieldClass.ratCast_mem _ b)
  have eq : (a : ℝ) + b * β = α := by
    unfold β
    rw [mul_div_cancel₀ _ hb.ne', add_sub_cancel]
  have x := Scaled.of_computes (Computes.variable_bit bounds mem)
  obtain ⟨c, hc, _, pc⟩ := ((Scaled.rat a).add ((Scaled.rat b).mul x)).eval q
  refine ⟨β, _, bounds, mem, pc, ?_, ?_⟩
  · change c * aeval ((a : ℝ) + b * β) q = 0
    rw [eq, hq, mul_zero]
  · intro r hr e L hL
    have root : aeval ((a : ℝ) + b * r) q = 0 := (mul_eq_zero.mp e).resolve_left hc
    have l := (mul_lt_mul_of_pos_left hr.1 hb)
    have u := (mul_lt_mul_of_pos_left hr.2 hb)
    have er : (a : ℝ) + b * r = α := by
      apply unique
      · change (q.map _).IsRoot _
        rwa [IsRoot.def, eval_map, ← aeval_def]
      · linarith
      · linarith
    rw [← er]
    exact L.add_mem (SubfieldClass.ratCast_mem _ a)
      (L.mul_mem (SubfieldClass.ratCast_mem _ b) hL)

end Matrat
