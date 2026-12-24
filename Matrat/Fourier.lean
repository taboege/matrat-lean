module

public import Matrat.Projection

/-!
# Arithmetic on the biases of bits

Independent XOR multiplies biases. A fair bit selecting one of two inputs
averages their biases. Independence of the selected value and the selector
expresses equality of the input biases.

A map preserving bit operations and independence may change individual
probabilities. We prove that two independence statements suffice to keep
a bit fair when the image of a designated bit is nonconstant.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (x y : Bit) : sign (x + y) = sign x * sign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> simp

variable {m n : Sample}

/-- The bias of x is Pr(x = 0) − Pr(x = 1), its nontrivial Fourier coefficient. -/
def bias (x : Bits m) := m.avg (fun u => sign (x u))

@[simp] theorem bias_zero (m : Sample) : bias (m := m) 0 = 1 := by simp [bias]
@[simp] theorem bias_one (m : Sample) : bias (m := m) 1 = -1 := by simp [bias]

/-- A bias is a signed sum of the probabilities of the rows. -/
theorem bias_mem (K : Subfield ℝ) (h : ∀ u, m.p u ∈ K) (x : Bits m) : bias x ∈ K := by
  apply K.sum_mem
  intro u _
  apply K.mul_mem (h u)
  rcases bit_cases (x u) with e | e <;> simp [e]

theorem Varies.surjective {x : Bits m} (h : Varies x) : Function.Surjective x := by
  obtain ⟨a, b, ne⟩ := h
  intro k
  rcases bit_cases (x a) with p | p <;> rcases bit_cases (x b) with q | q
  · simp [p, q] at ne
  · rcases bit_cases k with rfl | rfl
    · exact ⟨a, p⟩
    · exact ⟨b, q⟩
  · rcases bit_cases k with rfl | rfl
    · exact ⟨b, q⟩
    · exact ⟨a, p⟩
  · simp [p, q] at ne

theorem bias_bounds (x : Bits m) (h : Varies x) : -1 < bias x ∧ bias x < 1 := by
  obtain ⟨u, hu⟩ := h.surjective 0
  obtain ⟨v, hv⟩ := h.surjective 1
  have l := m.avg_pos (fun w => sign (x w) + 1)
    (by intro w; rcases bit_cases (x w) with e | e <;> simp [e]) u (by simp [hu])
  have r := m.avg_pos (fun w => sign (x w) * (-1) + 1)
    (by intro w; rcases bit_cases (x w) with e | e <;> simp [e]) v (by simp [hv])
  rw [avg_add, avg_const] at l
  rw [avg_add, avg_const, avg_mul] at r
  unfold bias
  constructor <;> linarith

theorem bias_mul {x y : Bits m} (h : m.Ind x y) : bias (x + y) = bias x * bias y := by
  simpa only [bias, Pi.add_apply, sign_add] using h sign sign

/-- Independence of two bits needs only one mixed moment. -/
theorem ind_of_bias (x y : Bits m) (h : bias (x + y) = bias x * bias y) : m.Ind x y := by
  have affine (f : Bit → ℝ) : ∃ a b : ℝ, f = fun t => sign t * a + b := by
    refine ⟨(f 0 - f 1) / 2, (f 0 + f 1) / 2, funext fun t => ?_⟩
    rcases bit_cases t with rfl | rfl <;> simp <;> ring
  intro f g
  obtain ⟨a, b, rfl⟩ := affine f
  obtain ⟨c, d, rfl⟩ := affine g
  have e (u) : (sign (x u) * a + b) * (sign (y u) * c + d) =
      sign ((x + y) u) * (a * c) + sign (x u) * (a * d) + sign (y u) * (b * c) + b * d := by
    rw [Pi.add_apply, sign_add]
    ring
  simp only [e, avg_add, avg_mul, avg_const]
  unfold bias at h
  rw [h]
  ring

theorem fair_bias {x : Bits m} (h : Fair x) : bias x = 0 := by
  rw [bias, h, avg_coin, sign_zero, sign_one]
  norm_num

/-- The selector returns x when e = 0 and y when e = 1. -/
def select (x y e : Bits m) : Bits m := x + e * (x + y)

/-- It suffices for e to be independent of each input separately. -/
theorem selection (x y e : Bits m) (he : bias e = 0) (a : m.Ind x e) (b : m.Ind y e) :
    bias (select x y e) = (bias x + bias y) / 2 ∧
    bias (select x y e + e) = (bias x - bias y) / 2 := by
  have p := bias_mul a
  have q := bias_mul b
  rw [he, mul_zero] at p q
  have l (u) : sign (select x y e u) * 2 =
      sign (x u) + sign (y u) + sign ((x + e) u) + sign ((y + e) u) * (-1) := by
    rcases bit_cases (e u) with k | k <;>
      simp [select, k, sign_add] <;> ring
  have r (u) : sign ((select x y e + e) u) * 2 =
      sign (x u) + sign (y u) * (-1) + sign ((x + e) u) + sign ((y + e) u) := by
    rcases bit_cases (e u) with k | k <;>
      simp [select, k, sign_add] <;> ring
  have hl := congrArg m.avg (funext l)
  have hr := congrArg m.avg (funext r)
  unfold bias at *
  simp only [avg_add, avg_mul, p, q] at hl hr
  constructor <;> linarith

/-- Independence of the output and the selector tests equality of biases. -/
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

/-- If both x and x + s are independent of s, multiplying biases twice gives
bias x = bias x * (bias s)². A nonconstant s has bias strictly between −1 and 1. -/
theorem fair_of_ind (s x : Bits m) (hs : Varies s) (i : m.Ind x s) (j : m.Ind (x + s) s) :
    bias x = 0 := by
  have eq := bias_mul j
  rw [add_assoc, show s + s = 0 from funext fun _ => bit_add_self _, add_zero, bias_mul i] at eq
  obtain ⟨lower, upper⟩ := bias_bounds s hs
  have product : bias x * ((1 - bias s) * (1 + bias s)) = 0 := by linarith
  exact (mul_eq_zero.mp product).resolve_right (mul_pos (by linarith) (by linarith)).ne'

namespace BitHom

variable (R : BitHom m n)

theorem zero : R.map 0 = 0 := by
  have e := R.add 0 0
  rw [zero_add, show R.map 0 + R.map 0 = 0 from funext fun u => bit_add_self _] at e
  exact e

theorem select_eq (x y e : Bits m) :
    R.map (select x y e) = select (R.map x) (R.map y) (R.map e) := by
  rw [select, R.add, R.mul, R.add, select]

/-- If the image of s is nonconstant, every fair bit independent of s stays fair. -/
theorem map_fair (s x : Bits m) (hs : Varies (R.map s)) (hx : bias x = 0) (i : m.Ind x s) :
    bias (R.map x) = 0 := by
  have j : m.Ind (x + s) s := by
    apply ind_of_bias
    rw [add_assoc, show s + s = 0 from funext fun _ => bit_add_self _, add_zero,
      bias_mul i, hx, zero_mul, zero_mul]
  apply fair_of_ind _ _ hs (R.ind _ _ i)
  rw [← R.add]
  exact R.ind _ _ j

/-- An independent fair selector e compares the biases of x and s. -/
theorem map_bias_eq (x s e : Bits m) (hs : Varies (R.map s)) (he : bias e = 0)
    (a : m.Ind x e) (b : m.Ind s e) (eq : bias x = bias s) :
    bias (R.map x) = bias (R.map s) := by
  have h := R.ind _ _ ((comparison x s e he a b).mpr eq)
  rw [R.select_eq] at h
  exact (comparison _ _ _ (R.map_fair s e hs he b.symm) (R.ind _ _ a) (R.ind _ _ b)).mp h

end BitHom
end Matrat
