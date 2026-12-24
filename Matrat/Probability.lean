module

public import Matrat.Definitions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite expectations, independent products and the two CI tests used below. -/

@[expose] public section
noncomputable section
namespace Matrat

/-- Addition and multiplication of bits are XOR and AND. -/
abbrev Bit := ZMod 2

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem bit_add_self (x : Bit) : x + x = 0 := by revert x; decide
@[simp] theorem bit_mul_self (x : Bit) : x * x = x := by revert x; decide
@[simp] theorem bit_add_cancel (x y : Bit) : x + (x + y) = y := by revert x y; decide

namespace Sample

variable (m n : Sample)

instance : Nonempty m.Ω := by
  by_contra! h
  simpa using m.total

def avg (f : m.Ω → ℝ) := ∑ u, m.p u * f u

@[simp] theorem avg_const (r : ℝ) : m.avg (fun _ => r) = r := by
  rw [avg, ← Finset.sum_mul, m.total, one_mul]

theorem avg_add (f g : m.Ω → ℝ) :
    m.avg (fun u => f u + g u) = m.avg f + m.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (r : ℝ) (f : m.Ω → ℝ) :
    m.avg (fun u => f u * r) = m.avg f * r := by
  simp [avg, Finset.sum_mul, mul_assoc]

theorem avg_pos (f : m.Ω → ℝ) (h : ∀ u, 0 ≤ f u) (u : m.Ω) (hu : 0 < f u) :
    0 < m.avg f :=
  Finset.sum_pos' (fun v _ => mul_nonneg (m.pos v).le (h v))
    ⟨u, Finset.mem_univ _, mul_pos (m.pos u) hu⟩

/-- Independence tested against all real functions of each variable. -/
def Ind {A C : Type} (X : m.Ω → A) (Y : m.Ω → C) : Prop :=
  ∀ (f : A → ℝ) (g : C → ℝ),
    m.avg (fun u => f (X u) * g (Y u)) =
      m.avg (fun u => f (X u)) * m.avg (fun u => g (Y u))

abbrev prod : Sample where
  Ω := m.Ω × n.Ω
  p u := m.p u.1 * n.p u.2
  pos u := mul_pos (m.pos _) (n.pos _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, n.total, m.total]

theorem avg_prod (f : m.Ω × n.Ω → ℝ) :
    (m.prod n).avg f = m.avg (fun x => n.avg (fun y => f (x, y))) := by
  rw [avg, Fintype.sum_prod_type]
  simp [avg, Finset.mul_sum, mul_assoc]

@[simp] theorem avg_fst (f : m.Ω → ℝ) :
    (m.prod n).avg (fun u : m.Ω × n.Ω => f u.1) = m.avg f := by
  simp [avg_prod]

@[simp] theorem avg_snd (f : n.Ω → ℝ) :
    (m.prod n).avg (fun u : m.Ω × n.Ω => f u.2) = n.avg f := by
  simp [avg_prod]

theorem independent : (m.prod n).Ind (A := m.Ω) (C := n.Ω) Prod.fst Prod.snd := by
  intro f g
  have inner (x : m.Ω) : n.avg (fun y => f x * g y) = f x * n.avg g := by
    simp_rw [mul_comm (f x)]
    exact n.avg_mul _ _
  rw [avg_fst m n f, avg_snd m n g, avg_prod]
  simp only [inner, avg_mul]

variable {m} {A C D E : Type} {X : m.Ω → A} {Y : m.Ω → C}

theorem Ind.symm (h : m.Ind X Y) : m.Ind Y X := by
  intro f g
  simp only [mul_comm (f _), h g f, mul_comm (m.avg (fun u => f (Y u)))]

theorem Ind.map (h : m.Ind X Y) (f : A → D) (g : C → E) :
    m.Ind (fun u => f (X u)) (fun u => g (Y u)) :=
  fun p q => h (p ∘ f) (q ∘ g)

theorem Ind.fst (h : m.Ind X Y) (n : Sample) :
    (m.prod n).Ind (fun u : m.Ω × n.Ω => X u.1) (fun u => Y u.1) := by
  intro f g
  simpa only [avg_prod, avg_const] using h f g

theorem Ind.snd (h : m.Ind X Y) (n : Sample) :
    (n.prod m).Ind (fun u : n.Ω × m.Ω => X u.2) (fun u => Y u.2) := by
  intro f g
  simpa only [avg_prod, avg_const] using h f g

/-- The support of an independent pair is the product of the two supports. -/
theorem Ind.mix (h : m.Ind X Y) (u v : m.Ω) :
    ∃ w, X w = X u ∧ Y w = Y v := by
  classical
  let f (x : A) : ℝ := if x = X u then 1 else 0
  let g (y : C) : ℝ := if y = Y v then 1 else 0
  have hf := m.avg_pos (fun w => f (X w))
    (by intro; unfold f; split <;> simp) u (by simp [f])
  have hg := m.avg_pos (fun w => g (Y w))
    (by intro; unfold g; split <;> simp) v (by simp [g])
  have hp := mul_pos hf hg
  rw [← h f g] at hp
  by_contra! hn
  have hz : (fun w => f (X w) * g (Y w)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases e : X w = X u
    · simp [g, hn w e]
    · simp [f, e]
  simp [hz] at hp

end Sample

/-- A function constant on the fibers of X factors through X. -/
theorem factor {Ω A C : Type} [Nonempty C] (X : Ω → A) (f : Ω → C)
    (h : ∀ u v, X u = X v → f u = f v) : ∃ g : A → C, f = g ∘ X := by
  classical
  let g (a : A) := if e : ∃ u, X u = a then f e.choose else Classical.arbitrary C
  refine ⟨g, funext fun u => ?_⟩
  have e : ∃ v, X v = X u := ⟨u, rfl⟩
  simp only [Function.comp_apply, g, dite_eq_left e]
  exact h _ _ e.choose_spec.symm

namespace Law

variable {I : Type} (L : Law I)

@[simp] theorem empty (u : L.Ω) (f) :
    L.onFiber ∅ u f = L.toSample.avg f := by simp [onFiber, agree, Sample.avg]

theorem uncond (s t : Set I) : L.holds ⟨s, t, ∅⟩ ↔
    ∀ f g, L.depends s f → L.depends t g →
      L.toSample.avg (fun u => f u * g u) = L.toSample.avg f * L.toSample.avg g := by
  simp [holds]

/-- A nonnegative function positive somewhere on the fiber has positive integral. -/
theorem onFiber_pos {s : Set I} {u v : L.Ω} (f : L.Ω → ℝ)
    (hf : ∀ w, 0 ≤ f w) (hv : 0 < f v) (he : L.agree s u v) :
    0 < L.onFiber s u f := by
  classical
  apply Finset.sum_pos'
  · intro w _
    split
    · exact mul_nonneg (L.pos w).le (hf w)
    · exact le_rfl
  · exact ⟨v, Finset.mem_univ _, by rw [ite_eq_left he]; exact mul_pos (L.pos v) hv⟩

theorem onFiber_of_depends (s : Set I) (u : L.Ω) (f : L.Ω → ℝ) (hf : L.depends s f) :
    L.onFiber s u f = L.onFiber s u (fun _ => 1) * f u := by
  classical
  unfold onFiber
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : L.agree s u v
  · simp [e, hf u v e]
  · simp [e]

/-- A variable is conditionally independent of itself exactly when it is constant
on each conditioning fiber. Two distinct values would give disjoint events of
positive conditional probability. -/
theorem fd (i : I) (s : Set I) :
    L.holds ⟨{i}, {i}, s⟩ ↔ ∀ u v, L.agree s u v → L.X i u = L.X i v := by
  classical
  constructor
  · intro h u v e
    by_contra ne
    let f (w : L.Ω) : ℝ := if L.X i w = L.X i u then 1 else 0
    let g (w : L.Ω) : ℝ := if L.X i w = L.X i u then 0 else 1
    have hf : L.depends {i} f := fun a b hab => by simp [f, hab i (by simp)]
    have hg : L.depends {i} g := fun a b hab => by simp [g, hab i (by simp)]
    have pf : 0 < L.onFiber s u f := L.onFiber_pos f
      (by intro; unfold f; split <;> simp) (v := u) (by simp [f]) (fun _ _ => rfl)
    have pg := L.onFiber_pos g (by intro; unfold g; split <;> simp) (by simp [g, Ne.symm ne]) e
    have hp := mul_pos pf pg
    rw [← h f g hf hg u] at hp
    have hz : (fun w => f w * g w) = fun _ => (0 : ℝ) := by
      funext w
      by_cases a : L.X i w = L.X i u <;> simp [a, f, g]
    rw [hz] at hp
    simp [onFiber] at hp
  · intro h f g hf hg u
    have determines (v w) (e : L.agree s v w) : L.agree {i} v w := by
      simpa [agree] using h _ _ e
    have hf' : L.depends s f := fun v w e => hf v w (determines v w e)
    have hg' : L.depends s g := fun v w e => hg v w (determines v w e)
    rw [L.onFiber_of_depends s u _ (fun v w e => congrArg₂ (· * ·) (hf' v w e) (hg' v w e)),
      L.onFiber_of_depends _ _ _ hf', L.onFiber_of_depends _ _ _ hg']
    ring

end Law
end Matrat
