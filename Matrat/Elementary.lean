module

public import Matrat.Probability

/-!
# From elementary statements to tuples

On each positive conditioning fiber, independence says that observing the
second tuple leaves the conditional mean of every function of the first
tuple unchanged. This gives the chain rule even for overlapping tuples.
-/

@[expose] public section
noncomputable section
namespace Matrat.Law

variable {I : Type} (L : Law I) (s t k : Set I)

theorem symmetry : L.holds ⟨s, t, k⟩ ↔ L.holds ⟨t, s, k⟩ := by
  rw [L.holds_iff_factorization, L.holds_iff_factorization]
  constructor <;> intro h f g hf hg u <;>
    simpa only [mul_comm (g _), mul_comm (L.onFiber k u g)] using h g f hg hf u

theorem same_fiber {u v} (h : L.agree k u v) (w) : L.agree k u w ↔ L.agree k v w :=
  ⟨fun e i hi => (h i hi).symm.trans (e i hi), fun e i hi => (h i hi).trans (e i hi)⟩

theorem fiber_eq (f : L.Ω → ℝ) {u v} (e : L.agree k u v) :
    L.onFiber k u f = L.onFiber k v f := by
  classical
  simp only [onFiber, L.same_fiber k e]

theorem fiber_pos (u) : 0 < L.onFiber k u (fun _ => 1) :=
  L.onFiber_pos _ (fun _ => zero_le_one) (v := u) zero_lt_one (fun _ _ => rfl)

/-- Conditional expectation given the values of the variables in k at row u. -/
def mean (u : L.Ω) (f : L.Ω → ℝ) := L.onFiber k u f / L.onFiber k u (fun _ => 1)

theorem agree_union (u v) : L.agree (t ∪ k) u v ↔ L.agree t u v ∧ L.agree k u v := by
  simp only [agree, Set.forall_mem_union]

/-- The indicator of one value of t suffices to compare the two means. -/
theorem mean_of_holds (h : L.holds ⟨s, t, k⟩) (f) (hf : L.depends s f) (u) :
    L.mean (t ∪ k) u f = L.mean k u f := by
  classical
  let g (v) : ℝ := if L.agree t u v then 1 else 0
  have hg : L.depends t g := by
    intro v w e
    have same : L.agree t u v ↔ L.agree t u w :=
      ⟨fun b i hi => (b i hi).trans (e i hi), fun b i hi => (b i hi).trans (e i hi).symm⟩
    simp [g, same]
  have restrict (p : L.Ω → ℝ) :
      L.onFiber k u (fun v => p v * g v) = L.onFiber (t ∪ k) u p := by
    unfold onFiber
    apply Finset.sum_congr rfl
    intro v _
    by_cases a : L.agree t u v <;> simp [g, L.agree_union, a]
  rw [mean, mean, div_eq_div_iff (L.fiber_pos _ _).ne' (L.fiber_pos _ _).ne',
    ← restrict, ← restrict]
  simpa using (L.holds_iff_factorization s t k).mp h f g hf hg u

/-- Conversely, partition each k-fiber by the values of t. On each part, g
is constant and the mean of f agrees with its mean on the entire fiber. -/
theorem holds_of_mean (h : ∀ f, L.depends s f → ∀ u, L.mean (t ∪ k) u f = L.mean k u f) :
    L.holds ⟨s, t, k⟩ := by
  classical
  apply (L.holds_iff_factorization s t k).mpr
  intro f g hf hg u
  let rows := Finset.univ.filter (L.agree k u)
  let key := L.tuple t
  have key_eq := L.tuple_eq_iff t
  have split_sum (p : L.Ω → ℝ) : L.onFiber k u p =
      ∑ z ∈ rows.image key, ∑ v ∈ rows with key v = z, L.p v * p v := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem key)]
    exact (Finset.sum_filter _ _).symm
  rw [split_sum, split_sum g, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have same := (Finset.mem_filter.mp hw).2
  have sum_part (p : L.Ω → ℝ) :
      (∑ v ∈ rows with key v = key w, L.p v * (p v * g v)) =
        L.onFiber (t ∪ k) w p * g w := by
    unfold onFiber
    rw [Finset.sum_mul, Finset.sum_filter]
    unfold rows
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases d : key v = key w
    · have c := (key_eq w v).mp d.symm
      simp [d, L.agree_union, c, L.same_fiber _ same, hg v w ((key_eq _ _).mp d),
        ite_mul, mul_assoc]
    · have c := mt (key_eq w v).mpr (Ne.symm d)
      simp [d, L.agree_union, c]
  have sum_g := sum_part (fun _ => 1)
  simp only [one_mul] at sum_g
  rw [sum_part, sum_g, L.fiber_eq k f same, L.fiber_eq k (fun _ => 1) same]
  have means := h f hf w
  rw [mean, mean, div_eq_div_iff (L.fiber_pos _ _).ne' (L.fiber_pos _ _).ne'] at means
  rw [mul_right_comm, means, mul_assoc]

theorem mean_test : L.holds ⟨s, t, k⟩ ↔
    ∀ f, L.depends s f → ∀ u, L.mean (t ∪ k) u f = L.mean k u f :=
  ⟨L.mean_of_holds s t k, L.holds_of_mean s t k⟩

/-- The chain rule splits the tuple on the right in two. -/
theorem chain (a : Set I) : L.holds ⟨s, a ∪ t, k⟩ ↔
    L.holds ⟨s, t, k⟩ ∧ L.holds ⟨s, a, t ∪ k⟩ := by
  have smaller (h : L.holds ⟨s, a ∪ t, k⟩) : L.holds ⟨s, t, k⟩ := by
    rw [L.holds_iff_factorization] at h ⊢
    exact fun f g hf hg => h f g hf (fun u v e => hg u v (fun i hi => e i (Or.inr hi)))
  constructor
  · intro h
    refine ⟨smaller h, (L.mean_test _ _ _).mpr ?_⟩
    intro f hf u
    rw [← Set.union_assoc, (L.mean_test _ _ _).mp h f hf u,
      (L.mean_test _ _ _).mp (smaller h) f hf u]
  · rintro ⟨h, g⟩
    apply (L.mean_test _ _ _).mpr
    intro f hf u
    rw [Set.union_assoc, (L.mean_test _ _ _).mp g f hf u, (L.mean_test _ _ _).mp h f hf u]

theorem trivial_right (h : t ⊆ k) : L.holds ⟨s, t, k⟩ := by
  rw [L.mean_test, Set.union_eq_self_of_subset_left h]
  simp

variable [Finite I] (M : Law I)

/-- We split the right tuple into singletons and enlarge the conditioning set. -/
theorem lift_right (h : ∀ j k, L.holds ⟨s, {j}, k⟩ → M.holds ⟨s, {j}, k⟩) :
    L.holds ⟨s, t, k⟩ → M.holds ⟨s, t, k⟩ := by
  induction t, t.toFinite using Set.Finite.induction_on with
  | empty => exact fun _ => M.trivial_right _ _ _ (Set.empty_subset _)
  | @insert j t _ _ ih =>
    rw [← Set.singleton_union, L.chain, M.chain]
    exact fun e => ⟨ih e.1, h j _ e.2⟩

/-- Preservation of all true elementary statements implies preservation of all
true statements. The reverse implication between the two laws is not assumed. -/
theorem transfer (h : ∀ c : CI I, c.elementary → L.holds c → M.holds c)
    (c : CI I) : L.holds c → M.holds c := by
  obtain ⟨a, b, d⟩ := c
  apply L.lift_right _ _ _ M
  intro j e
  rw [L.symmetry, M.symmetry]
  apply L.lift_right _ _ _ M
  intro i f
  by_cases hi : i ∈ f
  · exact fun _ => M.trivial_right _ _ _ (Set.singleton_subset_iff.mpr hi)
  by_cases hj : j ∈ f
  · rw [M.symmetry]
    exact fun _ => M.trivial_right _ _ _ (Set.singleton_subset_iff.mpr hj)
  exact h _ ⟨j, i, rfl, rfl, hj, hi⟩

end Matrat.Law
