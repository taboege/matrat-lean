module

public import Matrat.Projection

/-! The binary Fourier coefficient, fair selection and comparison of laws. -/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

def sign (b : B) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (x y : B) : sign (x+y) = sign x * sign y := by
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> simp

variable {m n : Sample}

def bias (x : Bits m) := m.avg (fun u => sign (x u))

@[simp] theorem bias_zero (m : Sample) : bias (m := m) 0 = 1 := by simp [bias]
@[simp] theorem bias_one (m : Sample) : bias (m := m) 1 = -1 := by simp [bias]

theorem bias_mem (K : Subfield ℝ) (h : ∀ u, m.p u ∈ K) (x : Bits m) : bias x ∈ K := by
  apply K.sum_mem
  intro u _
  apply K.mul_mem (h u)
  rcases bit (x u) with e | e <;> simp [e]

theorem bias_bounds (x : Bits m) (h : Varies x) : -1 < bias x ∧ bias x < 1 := by
  obtain ⟨a,b,ne⟩ := h
  have both (k : B) : ∃ u, x u = k := by
    rcases bit (x a) with p | p <;> rcases bit (x b) with q | q <;>
      rcases bit k with rfl | rfl <;> first | exact ⟨a,p⟩ | exact ⟨b,q⟩ | simp [p,q] at ne
  obtain ⟨u, hu⟩ := both 0
  obtain ⟨v, hv⟩ := both 1
  have l := m.avg_pos (fun w => sign (x w) + 1)
    (by intro w; rcases bit (x w) with e | e <;> simp [e]) u (by simp [hu])
  have r := m.avg_pos (fun w => sign (x w) * (-1) + 1)
    (by intro w; rcases bit (x w) with e | e <;> simp [e]) v (by simp [hv])
  rw [avg_add, avg_const] at l
  rw [avg_add, avg_const, avg_mul] at r
  unfold bias
  constructor <;> linarith

theorem bias_mul {x y : Bits m} (h : m.Ind x y) : bias (x+y) = bias x * bias y := by
  simpa only [bias, Pi.add_apply, sign_add] using h sign sign

/-- Independence of two bits needs only one mixed moment. -/
theorem ind_of_bias (x y : Bits m) (h : bias (x+y) = bias x * bias y) : m.Ind x y := by
  have affine (f : B → ℝ) : ∃ a b : ℝ, f = fun t => sign t * a + b := by
    refine ⟨(f 0 - f 1)/2, (f 0 + f 1)/2, funext fun t => ?_⟩
    rcases bit t with rfl | rfl <;> simp <;> ring
  intro f g
  obtain ⟨a,b,rfl⟩ := affine f
  obtain ⟨c,d,rfl⟩ := affine g
  have e (u) : (sign (x u) * a + b) * (sign (y u) * c + d) =
      sign ((x+y) u) * (a*c) + sign (x u) * (a*d) + sign (y u) * (b*c) + b*d := by
    rw [Pi.add_apply, sign_add]
    ring
  simp only [e, avg_add, avg_mul, avg_const]
  unfold bias at h
  rw [h]
  ring

theorem fair_bias {x : Bits m} (h : Fair x) : bias x = 0 := by
  rw [bias, h, avg_coin, sign_zero, sign_one]
  norm_num

def select (x y e : Bits m) : Bits m := x + e * (x+y)

theorem selection (x y e : Bits m) (he : bias e = 0) (a : m.Ind x e) (b : m.Ind y e) :
    bias (select x y e) = (bias x + bias y)/2 ∧
    bias (select x y e + e) = (bias x - bias y)/2 := by
  have p := bias_mul a
  have q := bias_mul b
  rw [he, mul_zero] at p q
  have l (u) : sign (select x y e u) * 2 =
      sign (x u) + sign (y u) + sign ((x+e) u) + sign ((y+e) u) * (-1) := by
    rcases bit (e u) with k | k <;>
      simp [select, k, sign_add] <;> ring
  have r (u) : sign ((select x y e + e) u) * 2 =
      sign (x u) + sign (y u) * (-1) + sign ((x+e) u) + sign ((y+e) u) := by
    rcases bit (e u) with k | k <;>
      simp [select, k, sign_add] <;> ring
  have hl := congrArg m.avg (funext l)
  have hr := congrArg m.avg (funext r)
  unfold bias at *
  simp only [avg_add, avg_mul, p, q] at hl hr
  constructor <;> linarith

theorem comparison (x y e : Bits m) (he : bias e = 0) (a : m.Ind x e) (b : m.Ind y e) :
    m.Ind (select x y e) e ↔ bias x = bias y := by
  have t := (selection x y e he a b).2
  constructor
  · intro h
    rw [bias_mul h, he, mul_zero] at t
    linarith
  · intro h
    apply ind_of_bias
    rw [t, h, he]
    ring

namespace Reading

variable (R : Reading m n)

theorem zero : R.Y 0 = 0 := by
  have e := R.add 0 0
  rw [zero_add, show R.Y 0 + R.Y 0 = 0 from funext fun u => twice _] at e
  exact e

theorem select_eq (x y e : Bits m) :
    R.Y (select x y e) = select (R.Y x) (R.Y y) (R.Y e) := by
  rw [select, R.add, R.mul, R.add, select]

/-- An independent fair bit stays fair in each nonconstant source coordinate. -/
theorem fair (s x : Bits m) (hs : Varies (R.Y s)) (hx : bias x = 0) (i : m.Ind x s) :
    bias (R.Y x) = 0 := by
  have j : m.Ind (x+s) s := by
    apply ind_of_bias
    rw [add_assoc, show s+s = 0 from funext fun u => twice _, add_zero, bias_mul i, hx, zero_mul,
      zero_mul]
  have h := bias_mul (R.ind _ _ j)
  rw [R.add, add_assoc, show R.Y s + R.Y s = 0 from funext fun u => twice _, add_zero,
    bias_mul (R.ind _ _ i)] at h
  obtain ⟨l,r⟩ := bias_bounds _ hs
  have p : bias (R.Y x) * ((1 - bias (R.Y s)) * (1 + bias (R.Y s))) = 0 := by
    linarith
  exact (mul_eq_zero.mp p).resolve_right (mul_pos (by linarith) (by linarith)).ne'

theorem equal (x s e : Bits m) (hs : Varies (R.Y s)) (he : bias e = 0)
    (a : m.Ind x e) (b : m.Ind s e) (eq : bias x = bias s) :
    bias (R.Y x) = bias (R.Y s) := by
  have h := R.ind _ _ ((comparison x s e he a b).mpr eq)
  rw [R.select_eq] at h
  exact (comparison _ _ _ (R.fair s e hs he b.symm) (R.ind _ _ a) (R.ind _ _ b)).mp h

end Reading
end Matrat
