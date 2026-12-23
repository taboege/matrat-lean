module

public import Matrat.Model

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev coin : Sample where
  Ω := B
  p _ := 1 / 2
  pos _ := by norm_num
  total := by
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    rw [Fin.sum_univ_two]
    norm_num

theorem avg_coin (f : B → ℝ) : coin.avg f = (f 0 + f 1) / 2 := by
  change ∑ b : Fin 2, (1 / 2 : ℝ) * f b = _
  rw [Fin.sum_univ_two]
  change 1 / 2 * f 0 + 1 / 2 * f 1 = _
  ring

variable {m n : Sample}

def Fair (b : Bits m) : Prop := ∀ f : B → ℝ, m.avg (fun u => f (b u)) = coin.avg f

theorem fair_id : Fair (m := coin) id := fun _ => rfl

theorem Fair.fst {b : Bits m} (h : Fair b) (n : Sample) :
    Fair (m := m.prod n) (fun u => b u.1) :=
  fun f => (m.avg_fst n (f ∘ b)).trans (h f)

theorem Fair.snd {b : Bits n} (h : Fair b) (m : Sample) :
    Fair (m := m.prod n) (fun u => b u.2) :=
  fun f => (m.avg_snd n (f ∘ b)).trans (h f)

theorem avg_shift (f : B → ℝ) (x : B) : coin.avg (fun y => f (x+y)) = coin.avg f := by
  rw [avg_coin, avg_coin]
  rcases bit x with rfl | rfl <;> simp [add_comm]

/-- An independent fair mask hides every function of the other factor. -/
theorem hide (x : Bits m) {y : Bits n} (h : Fair y) :
    (m.prod n).Ind Prod.fst (fun u => x u.1 + y u.2) := by
  intro f g
  have e (z : B) : n.avg (fun u => g (z + y u)) = coin.avg g :=
    (h (fun t => g (z+t))).trans (avg_shift g z)
  have a (r : ℝ) (z : B) :
      n.avg (fun u => r * g (z + y u)) = r * coin.avg g := by
    simp_rw [mul_comm r]
    rw [avg_mul, e]
  simp only [avg_prod, a, e, avg_const, avg_mul]

theorem hide_left {x : Bits m} (h : Fair x) (y : Bits n) :
    (m.prod n).Ind Prod.snd (fun u => x u.1 + y u.2) := by
  have swap (f : m.Ω × n.Ω → ℝ) :
      (m.prod n).avg f = (n.prod m).avg (fun u => f (u.2, u.1)) := by
    rw [avg_prod, avg_prod]
    simp only [avg, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  intro f g
  rw [swap, swap (fun u => f u.2), swap (fun u => g (x u.1 + y u.2))]
  simpa only [add_comm] using hide y h f g

end Matrat
