module

public import Matrat.Action
public import Mathlib.Data.Fintype.Pi

/-!
# A separating Boolean coordinate

A third independent bit T lets us keep f + T fixed while changing f.
The two resulting identities show that the actions at different points
commute and that a change of f changes its action. A common eigenvector
then supplies an exact bit for every variable simultaneously.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

variable {m n : Sample} {G : Type} [XorGroup G]

namespace Actions

theorem local_comm (M : Actions m n G) (f g : Bits m) (u x) :
    M.op f u (M.op g u x) = M.op g u (M.op f u x) := by
  rw [← M.times, mul_comm, M.times]

variable (M : Actions (extend m) n G)

abbrev P (f : Bits m) := M.op (up f)

theorem aux_comm (f : Bits m) (u v : n.Ω) (x : G) :
    M.P f u (M.op probe v x) = M.op probe v (M.P f u x) := by
  obtain ⟨w,h,k⟩ := M.realize u (M.W probe v)
  unfold P
  rw [← M.same _ (h f), ← M.same _ k, M.local_comm, M.same _ (h f), M.same _ k]

theorem commute (f g : Bits m) (u v : n.Ω) (x : G) :
    M.P f u (M.P g v x) = M.P g v (M.P f u x) := by
  let d := M.W (up g) u + M.W (up g) v
  obtain ⟨a, ha, ea⟩ := M.realize u d
  obtain ⟨b, hb, eb⟩ := M.realize v 0
  have e : M.W (up g + probe) a = M.W (up g + probe) b := by
    rw [M.add, M.add, ha, hb, ea, eb, add_zero]
    exact undo _ _
  have t (z : G) : M.P g v z = M.P g u z + M.op probe a z + M.op probe b z := by
    have k := M.same _ e z
    rw [M.plus, M.plus, M.same _ (ha g), M.same _ (hb g)] at k
    unfold P
    rw [k, add_assoc, dbl, add_zero]
  rw [t x, t (M.P f u x)]
  unfold P
  rw [M.linear, M.linear, M.local_comm (up f) (up g)]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (M.aux_comm f u a x)) (M.aux_comm f u b x)

/-- The diagonal identity follows by varying f and T by the same increment. -/
theorem diagonal (f : Bits m) (u v : n.Ω) :
    let d := M.W (up f) u + M.W (up f) v
    M.P f u d + M.P f v d = d := by
  let d := M.W (up f) u + M.W (up f) v
  obtain ⟨a, ha, ea⟩ := M.realize u d
  obtain ⟨b, hb, eb⟩ := M.realize v 0
  obtain ⟨c, hc, ec⟩ := M.realize v d
  have e : M.W (up f + probe) a = M.W (up f + probe) b := by
    rw [M.add, M.add, ha, hb, ea, eb, add_zero]
    exact undo _ _
  have p := M.diff _ (up f) e
  have q := M.diff probe (up f) (ea.trans ec.symm)
  have r := M.diff _ probe ((hc f).trans (hb f).symm)
  rw [add_mul, show up f * up f = up f from funext fun i => square _,
    M.add, M.add, M.plus, M.same _ (ha f), ha, hb, add_add_add_comm] at p
  rw [ha, hc] at q
  rw [mul_comm, ec, eb, add_zero, M.same _ (hc f)] at r
  have k := congrArg₂ (· + ·) q r
  rw [add_assoc, ← add_assoc (M.W _ c), dbl, zero_add] at k
  rw [k] at p
  change M.op (up f) u d + M.op (up f) v d = d
  change d + (M.op probe a d + M.op (up f) v d) =
    M.op (up f) u d + M.op probe a d at p
  rw [add_left_comm, add_comm (M.op _ u d)] at p
  rw [← add_left_cancel p, add_assoc, dbl, add_zero]

theorem idempotent (f : Bits m) (u x) : M.P f u (M.P f u x) = M.P f u x := by
  unfold P
  rw [← M.times, show up f * up f = up f from funext fun _ => square _]

theorem complement (f : Bits m) (u x) : M.P (1+f) u x = x + M.P f u x := by
  unfold P
  rw [show up (1+f) = 1 + up f from rfl, M.plus, M.one]

theorem distribute (f : Bits m) (u x y) : M.P f u (x + y) = M.P f u x + M.P f u y :=
  M.linear _ _ _ _

theorem eigenvector (s : Bits m) (u v : n.Ω) (ne : M.W (up s) u ≠ M.W (up s) v) :
    ∃ x, M.P s u x ≠ M.P s v x ∧ ∀ f w, M.P f w x = 0 ∨ M.P f w x = x := by
  classical
  suffices ∀ t : Finset (Bits m × n.Ω), ∃ x, M.P s u x ≠ M.P s v x ∧
      ∀ i ∈ t, M.P i.1 i.2 x = 0 ∨ M.P i.1 i.2 x = x by
    obtain ⟨x, h, k⟩ := this Finset.univ
    exact ⟨x,h,fun f w => k (f,w) (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨M.W (up s) u + M.W (up s) v, ?_, by simp⟩
    have h := M.diagonal s u v
    dsimp only at h
    intro e
    rw [e, dbl] at h
    exact ne (add_left_cancel (h.symm.trans (dbl (M.W (up s) u)).symm) |>.symm)
  | @insert i t _ ih =>
    obtain ⟨x, h, k⟩ := ih
    obtain ⟨f,w⟩ := i
    have old (g : Bits m) (j : Bits m × n.Ω) (hj : j ∈ t) :
        M.P j.1 j.2 (M.P g w x) = 0 ∨ M.P j.1 j.2 (M.P g w x) = M.P g w x := by
      rw [M.commute]
      rcases k j hj with e | e
      · exact Or.inl (by rw [e]; exact M.zero _ _)
      · exact Or.inr (by rw [e])
    by_cases e : M.P s u (M.P f w x) = M.P s v (M.P f w x)
    · refine ⟨M.P (1+f) w x, ?_, ?_⟩
      · rw [M.complement, M.distribute, M.distribute, e]
        exact fun a => h (add_right_cancel a)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | a
        · left
          change M.P f w (M.P (1+f) w x) = 0
          rw [M.complement, M.distribute, M.idempotent, dbl]
        · exact old _ _ a
    · refine ⟨M.P f w x, e, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | a
      · exact Or.inr (M.idempotent _ _ _)
      · exact old _ _ a

end Actions

/-- A single coordinate of all the data variables. -/
structure Reading (m n : Sample) where
  Y : Bits m → Bits n
  add (f g) : Y (f+g) = Y f + Y g
  mul (f g) : Y (f*g) = Y f * Y g
  one : Y 1 = 1
  ind (f g) : m.Ind f g → n.Ind (Y f) (Y g)

def Varies {Ω A : Type} (f : Ω → A) : Prop := ∃ u v, f u ≠ f v

theorem Actions.read (M : Actions (extend m) n G) (s : Bits m) (h : Varies (M.W (up s))) :
    ∃ R : Reading m n, Varies (R.Y s) := by
  classical
  obtain ⟨u,v,h⟩ := h
  obtain ⟨x, ne, ev⟩ := M.eigenvector s u v h
  have nz : x ≠ 0 := by
    rintro rfl
    exact ne ((M.zero _ _).trans (M.zero _ _).symm)
  let Y (f : Bits m) (w : n.Ω) : B := if M.P f w x = 0 then 0 else 1
  have respects (f : Bits m) (a b : n.Ω) (e : M.W (up f) a = M.W (up f) b) :
      Y f a = Y f b := by simp only [Y, Actions.P, M.same _ e]
  have plus (f g) (w) : M.P (f+g) w x = M.P f w x + M.P g w x := M.plus _ _ _ _
  have times (f g) (w) : M.P (f*g) w x = M.P f w (M.P g w x) := M.times _ _ _ _
  refine ⟨⟨Y, ?_, ?_, ?_, ?_⟩, u, v, ?_⟩
  · intro f g
    funext w
    rcases ev f w with a | a <;> rcases ev g w with b | b <;>
      simp [Y, plus, a, b, nz]
  · intro f g
    funext w
    have z : M.P f w 0 = 0 := M.zero _ _
    rcases ev g w with b | b <;> simp [Y, times, b, z, nz]
  · funext w
    have o : M.P 1 w x = x := M.one _ _
    simp [Y, o, nz]
  · intro f g hi
    exact M.base.ind f g hi (Y f) (Y g)
      (fun a b e => respects f a b (e f (fun _ _ => id)))
      (fun a b e => respects g a b (e g (fun _ _ => id)))
  · change Y s u ≠ Y s v
    rcases ev s u with a | a <;> rcases ev s v with b | b <;> simp [Y, a, b, nz] at ne ⊢

abbrev enlarged (m : Sample) := padded (extend (extend (extend m)))
abbrev source (s : Bits m) : Bits (enlarged m) := Mask.data (up (up (up s)))

theorem extract {A : Type} (M : Model (enlarged m) n A) (s : Bits m)
    (h : Varies (M.W (source s))) : ∃ R : Reading m n, Varies (R.Y s) := by
  obtain ⟨G, inst, V, e⟩ := Mask.coordinates M probe (fair_id.snd _)
  obtain ⟨u,v,h⟩ := h
  exact (actions V).read s ⟨u, v, fun k => h ((e _ u v).mp k)⟩

end Matrat
