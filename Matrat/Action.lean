module

public import Matrat.Mask

/-!
# Multiplication on differences

We write v for the additive coordinates. For a fresh bit Q the change in
v(fQ) when v(Q) moves from 0 to x defines the action of f on x. Comparing
b + Q at two points gives the same action on differences of arbitrary b.
Applying this to a second fresh bit gives composition of the actions.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev extend (m : Sample) := m.prod coin
abbrev up {m : Sample} (f : Bits m) : Bits (extend m) := fun u => f u.1
abbrev probe {m : Sample} : Bits (extend m) := Prod.snd

variable {m n : Sample} {G : Type} [XorGroup G]

namespace Frame

abbrev base (M : Frame (extend m) n G) : Frame m n G where
  toModel := M.toModel.left
  add b c := M.add (up b) (up c)
  full _ h := M.full _ (h.fst coin)

theorem mulFD (M : Frame m n G) (f g : Bits m) {u v : n.Ω}
    (hf : M.W f u = M.W f v) (hg : M.W g u = M.W g v) :
    M.W (f * g) u = M.W (f * g) v :=
  M.fd f g _ (fun _ _ a b => congrArg₂ (· * ·) a b) hf hg

variable (M : Frame (extend m) n G)

theorem realize (u : n.Ω) (x : G) :
    ∃ v, (∀ b, M.W (up b) v = M.W (up b) u) ∧ M.W probe v = x := by
  obtain ⟨w, hw⟩ := M.full probe (fair_id.snd m) x
  obtain ⟨v, p, q⟩ := M.mix _ _ (independent m coin) u w
  exact ⟨v, fun b => p _ (fun _ _ e => congrArg b e), (q probe (fun _ _ => id)).trans hw⟩

def atValue (u : n.Ω) (x : G) := (M.realize u x).choose

theorem keep (u : n.Ω) (x : G) (b : Bits m) :
    M.W (up b) (M.atValue u x) = M.W (up b) u := (M.realize u x).choose_spec.1 b

theorem get (u : n.Ω) (x : G) : M.W probe (M.atValue u x) = x :=
  (M.realize u x).choose_spec.2

def act (f : Bits m) (u : n.Ω) (x : G) :=
  M.W (up f * probe) (M.atValue u x) + M.W (up f * probe) (M.atValue u 0)

theorem act_eq (f : Bits m) {u v : n.Ω}
    (e : M.base.W f u = M.base.W f v) (x : G) : M.act f u x = M.act f v x := by
  have h (y : G) := M.mulFD (up f) probe
    (((M.keep u y f).trans e).trans (M.keep v y f).symm)
    ((M.get u y).trans (M.get v y).symm)
  exact congrArg₂ (· + ·) (h x) (h 0)

theorem act_zero (f : Bits m) (u : n.Ω) : M.act f u 0 = 0 := dbl _

theorem act_add (f g : Bits m) (u : n.Ω) (x : G) :
    M.act (f + g) u x = M.act f u x + M.act g u x := by
  unfold act
  rw [show up (f+g) = up f + up g from rfl, add_mul, M.add, M.add]
  ac_rfl

theorem act_one (u : n.Ω) (x : G) : M.act 1 u x = x := by
  unfold act
  rw [show up (m := m) 1 = 1 from rfl, one_mul, M.get, M.get, add_zero]

/-- The change in a product along a fiber is independent of the test bit. -/
theorem difference (f b : Bits m) {u v : n.Ω} (e : M.base.W f u = M.base.W f v) :
    M.base.W (f * b) u + M.base.W (f * b) v =
      M.act f u (M.base.W b u + M.base.W b v) := by
  let x := M.W (up b) u + M.W (up b) v
  have t : M.W (up b + probe) (M.atValue u x) = M.W (up b + probe) (M.atValue v 0) := by
    rw [M.add, M.add, M.keep, M.keep, M.get, M.get, add_zero]
    exact undo _ _
  have p := ((M.keep u x f).trans e).trans (M.keep v 0 f).symm
  have h := M.mulFD _ _ p t
  rw [mul_add, M.add, M.add, show up f * up b = up (f*b) from rfl, M.keep, M.keep] at h
  have k := M.mulFD _ probe ((M.keep v 0 f).trans (M.keep u 0 f |>.trans e).symm)
    ((M.get v 0).trans (M.get u 0).symm)
  rw [k] at h
  change M.W (up (f*b)) u + M.W (up (f*b)) v = M.act f u x
  unfold act
  apply add_left_cancel (a := M.W (up (f*b)) u)
  rw [undo, ← add_assoc, h, add_assoc, dbl, add_zero]

end Frame

/-- Multiplication by each bit acts on the same additive group at each point. -/
structure Actions (m n : Sample) (G : Type) [XorGroup G] extends Frame m n G where
  op : Bits m → n.Ω → G → G
  same (f : Bits m) {u v} : W f u = W f v → ∀ x, op f u x = op f v x
  zero (f : Bits m) (u) : op f u 0 = 0
  one (u x) : op 1 u x = x
  plus (f g : Bits m) (u x) : op (f+g) u x = op f u x + op g u x
  times (f g : Bits m) (u x) : op (f*g) u x = op f u (op g u x)
  linear (f : Bits m) (u x y) : op f u (x+y) = op f u x + op f u y
  diff (f b : Bits m) {u v} : W f u = W f v →
    W (f*b) u + W (f*b) v = op f u (W b u + W b v)

def actions (M : Frame (extend (extend m)) n G) : Actions m n G where
  toFrame := M.base.base
  op f := M.act (up f)
  same f := M.act_eq (up f)
  zero f := M.act_zero (up f)
  one := M.act_one
  plus f g := M.act_add (up f) (up g)
  diff f b := M.difference (up f) (up b)
  times f g u x := by
    let N := M.base
    have val (a : G) : M.left.W probe (N.atValue u a) = a := N.get u a
    have d (b : Bits m) := M.difference (up b) probe
      ((N.keep u x b).trans (N.keep u 0 b).symm)
    simp only [val, add_zero, M.act_eq _ (N.keep u x _)] at d
    have h := M.difference (up f) (up g * probe) ((N.keep u x f).trans (N.keep u 0 f).symm)
    rw [← mul_assoc, d g, M.act_eq _ (N.keep u x f)] at h
    exact (d (f*g)).symm.trans h
  linear f u x y := by
    let N := M.base
    have val (a : G) : M.left.W probe (N.atValue u a) = a := N.get u a
    have d (a b : G) := M.difference (up f) probe
      ((N.keep u a f).trans (N.keep u b f).symm)
    simp only [val, M.act_eq _ (N.keep u _ f)] at d
    have e (a : G) := d a 0
    simp only [add_zero] at e
    rw [← d x y, ← e x, ← e y, add_add_add_comm, dbl, add_zero]

end Matrat
