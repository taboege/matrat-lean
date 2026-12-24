module

public import Matrat.Fourier
public import Mathlib.Tactic.FieldSimp

/-!
# Finite binary circuits

We construct a probability space and an output bit for each operation.
If all input biases change from β to r while fair bits stay fair, the output
bias must be the specified function of r. Products of probability spaces
supply the independent inputs needed at each step.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

variable {m n d : Sample} {K : Subfield ℝ} {β r : ℝ}

/-- All row probabilities of the experiment lie in K. -/
def Over (K : Subfield ℝ) (m : Sample) : Prop := ∀ u, m.p u ∈ K

theorem Over.prod (h : Over K m) (k : Over K n) : Over K (m.prod n) :=
  fun u => K.mul_mem (h u.1) (k u.2)

theorem over_coin (K : Subfield ℝ) : Over K coin :=
  fun _ => K.div_mem K.one_mem (by norm_num)

/-- A single nonconstant bit with prescribed bias β. -/
abbrev input (β : ℝ) (h : -1 < β ∧ β < 1) : Sample where
  Ω := Bit
  p x := if x = 0 then (1 + β) / 2 else (1 - β) / 2
  pos x := by split <;> linarith [h.1, h.2]
  total := by
    change ∑ x : Fin 2, (if x = 0 then (1 + β) / 2 else (1 - β) / 2) = 1
    rw [Fin.sum_univ_two]
    simp
    ring

theorem input_bias (h : -1 < β ∧ β < 1) : bias (m := input β h) id = β := by
  change ∑ x : Fin 2, (if x = 0 then (1 + β) / 2 else (1 - β) / 2) * sign x = β
  rw [Fin.sum_univ_two]
  change (if (0 : Bit) = 0 then _ else _) * sign 0 +
    (if (1 : Bit) = 0 then _ else _) * sign 1 = β
  simp
  ring

theorem over_input (h : -1 < β ∧ β < 1) (e : β ∈ K) : Over K (input β h) := by
  intro x
  change (if x = 0 then (1 + β) / 2 else (1 - β) / 2) ∈ K
  split
  · exact K.div_mem (K.add_mem K.one_mem e) (by norm_num)
  · exact K.div_mem (K.sub_mem K.one_mem e) (by norm_num)

/-- Any bit of bias β acquires bias r, and every fair bit stays fair. These
conditions apply also to the output, which is crucial when its bias is zero. -/
structure BiasConditions (R : BitHom m n) (β r : ℝ) : Prop where
  copy (x : Bits m) : bias x = β → bias (R.map x) = r
  fair (x : Bits m) : bias x = 0 → bias (R.map x) = 0

abbrev BitHom.left (R : BitHom (m.prod d) n) : BitHom m n where
  map f := R.map (fun u => f u.1)
  add _ _ := R.add _ _
  mul _ _ := R.mul _ _
  one := R.one
  ind _ _ i := R.ind _ _ (i.fst d)

abbrev BitHom.right (R : BitHom (m.prod d) n) : BitHom d n where
  map f := R.map (fun u => f u.2)
  add _ _ := R.add _ _
  mul _ _ := R.mul _ _
  one := R.one
  ind _ _ i := R.ind _ _ (i.snd m)

theorem bias_fst (x : Bits m) (d : Sample) :
    bias (m := m.prod d) (fun u => x u.1) = bias x := m.avg_fst d (sign ∘ x)

theorem bias_snd (x : Bits d) (m : Sample) :
    bias (m := m.prod d) (fun u => x u.2) = bias x := m.avg_snd d (sign ∘ x)

theorem BiasConditions.left {R : BitHom (m.prod d) n} (c : BiasConditions R β r) :
    BiasConditions R.left β r :=
  ⟨fun x e => c.copy _ ((bias_fst x d).trans e), fun x e => c.fair _ ((bias_fst x d).trans e)⟩

theorem BiasConditions.right {R : BitHom (m.prod d) n} (c : BiasConditions R β r) :
    BiasConditions R.right β r :=
  ⟨fun x e => c.copy _ ((bias_snd x m).trans e), fun x e => c.fair _ ((bias_snd x m).trans e)⟩

/-- Some experiment over K has an output bit x of bias p(β). Its image under
every map satisfying the two bias conditions has bias p(r). -/
def Computes (K : Subfield ℝ) (β : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ (m : Sample) (x : Bits m), Over K m ∧ bias x = p β ∧
    ∀ (n : Sample) (R : BitHom m n) (r : ℝ), BiasConditions R β r → bias (R.map x) = p r

namespace Computes

variable {p q : ℝ → ℝ}

theorem variable_bit (h : -1 < β ∧ β < 1) (e : β ∈ K) : Computes K β id :=
  ⟨input β h, id, over_input h e, input_bias h, fun _ _ _ c => c.copy _ (input_bias h)⟩

theorem zero : Computes K β (fun _ => 0) :=
  ⟨coin, id, over_coin K, fair_bias fair_id, fun _ _ _ c => c.fair _ (fair_bias fair_id)⟩

theorem one : Computes K β (fun _ => 1) :=
  ⟨coin, 0, over_coin K, bias_zero _, fun _ R _ _ => by rw [R.zero, bias_zero]⟩

theorem neg_one : Computes K β (fun _ => -1) :=
  ⟨coin, 1, over_coin K, bias_one _, fun _ R _ _ => by rw [R.one, bias_one]⟩

/-- XOR of independent outputs realizes the product. -/
theorem mul (hp : Computes K β p) (hq : Computes K β q) :
    Computes K β (fun t => p t * q t) := by
  obtain ⟨a, x, ha, ex, px⟩ := hp
  obtain ⟨b, y, hb, ey, py⟩ := hq
  have i := (independent a b).map x y
  refine ⟨a.prod b, _, ha.prod hb, (bias_mul i).trans ?_, ?_⟩
  · rw [bias_fst x b, bias_snd y a, ex, ey]
  · intro n R t c
    rw [R.add, bias_mul (R.ind _ _ i)]
    exact congrArg₂ (· * ·) (px n R.left t c.left) (py n R.right t c.right)

/-- A fresh fair bit selects between the two outputs. -/
theorem average (hp : Computes K β p) (hq : Computes K β q) :
    Computes K β (fun t => (p t + q t) / 2) := by
  obtain ⟨a, x, ha, ex, px⟩ := hp
  obtain ⟨b, y, hb, ey, py⟩ := hq
  let z : Bits (a.prod b) := fun w => x w.1
  let w : Bits (a.prod b) := fun w => y w.2
  have i := independent (a.prod b) coin
  have j := i.map z id
  have k := i.map w id
  have e : bias (m := extend (a.prod b)) probe = 0 := fair_bias (fair_id.snd _)
  refine ⟨extend (a.prod b), select (up z) (up w) probe, (ha.prod hb).prod (over_coin _),
    (selection _ _ _ e j k).1.trans ?_, ?_⟩
  · rw [bias_fst z, bias_fst w, bias_fst x, bias_snd y, ex, ey]
  · intro n R t c
    rw [R.select_eq, (selection _ _ _ (c.fair _ e) (R.ind _ _ j) (R.ind _ _ k)).1]
    exact congrArg₂ (fun u v : ℝ => (u + v) / 2)
      (px n R.left.left t c.left.left) (py n R.left.right t c.left.right)

end Computes

/-- A pair of circuits computes a nonzero constant c and the function c · p.
Tracking c as well as the output lets us combine differently scaled circuits. -/
def Scaled (K : Subfield ℝ) (β : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ Computes K β (fun _ => c) ∧ Computes K β (fun t => c * p t)

namespace Scaled

variable {p q : ℝ → ℝ}

theorem of_computes (h : Computes K β p) : Scaled K β p :=
  ⟨1, one_ne_zero, Computes.one, by simpa⟩

/-- For scales a and b, we average (a · p) · b and a · (b · q).
The common scale of the sum is a · b / 2. -/
theorem add (hp : Scaled K β p) (hq : Scaled K β q) : Scaled K β (fun t => p t + q t) := by
  obtain ⟨a, na, ha, pa⟩ := hp
  obtain ⟨b, nb, hb, pb⟩ := hq
  refine ⟨a * b / 2, div_ne_zero (mul_ne_zero na nb) two_ne_zero, ?_, ?_⟩
  · simpa using (ha.mul hb).average Computes.zero
  · convert (pa.mul hb).average (ha.mul pb) using 1
    funext t
    ring

theorem mul (hp : Scaled K β p) (hq : Scaled K β q) : Scaled K β (fun t => p t * q t) := by
  obtain ⟨a, na, ha, pa⟩ := hp
  obtain ⟨b, nb, hb, pb⟩ := hq
  refine ⟨a * b, mul_ne_zero na nb, ha.mul hb, ?_⟩
  convert pa.mul pb using 1
  funext t
  ring

theorem nat (n : ℕ) : Scaled K β (fun _ => (n : ℝ)) := by
  induction n with
  | zero => simpa using of_computes (Computes.zero (K := K) (β := β))
  | succ n ih => simpa using ih.add (of_computes Computes.one)

theorem int (n : ℤ) : Scaled K β (fun _ => (n : ℝ)) := by
  cases n with
  | ofNat n => simpa using nat (K := K) (β := β) n
  | negSucc n => simpa using (of_computes Computes.neg_one).mul (nat (K := K) (β := β) (n + 1))

/-- For q = n / d, we use a · b · d as the scale and a · b · n as the output.
This realizes a rational constant using only multiplication and averaging. -/
theorem rat (q : ℚ) : Scaled K β (fun _ => (q : ℝ)) := by
  obtain ⟨a, na, ha, pa⟩ := int (K := K) (β := β) q.num
  obtain ⟨b, nb, hb, pb⟩ := nat (K := K) (β := β) q.den
  have nz : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨a * (b * q.den), mul_ne_zero na (mul_ne_zero nb nz), ha.mul pb, ?_⟩
  convert pa.mul hb using 1
  funext t
  rw [Rat.cast_def]
  field_simp

end Scaled
end Matrat
