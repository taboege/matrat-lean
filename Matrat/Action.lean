module

public import Matrat.Mask

/-!
# Multiplication on differences

The coordinates W take values in a common abelian group with x + x = 0.
Differences in this group are sums. For a new independent fair bit Q, the
change in W (f * Q) as W Q moves from 0 to x defines the action of f on x.
Adding Q to another bit b lets us compare two rows with W (b + Q) fixed.
The change in W (f * b) is then given by the same action.

A second independent fair bit lets us compute the action on sums and
check that multiplication of labels corresponds to composition.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

/-- We append an independent fair bit and lift the old bits along the first projection. -/
abbrev extend (m : Sample) := m.prod coin
abbrev up {m : Sample} (f : Bits m) : Bits (extend m) := fun u => f u.1

/-- The newly added bit. -/
abbrev probe {m : Sample} : Bits (extend m) := Prod.snd

variable {m n : Sample} {G : Type} [BooleanGroup G]

namespace AdditiveModel

abbrev base (M : AdditiveModel (extend m) n G) : AdditiveModel m n G where
  toModel := M.toModel.left
  add b c := M.add (up b) (up c)
  full _ h := M.full _ (h.fst coin)

theorem mulFD (M : AdditiveModel m n G) (f g : Bits m) {u v : n.Ω}
    (hf : M.W f u = M.W f v) (hg : M.W g u = M.W g v) :
    M.W (f * g) u = M.W (f * g) v :=
  M.fd f g _ (fun _ _ a b => congrArg₂ (· * ·) a b) hf hg

variable (M : AdditiveModel (extend m) n G)

/-- Any value of the new coordinate can be combined with all old observations. -/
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

/-- Shifting the new bit compensates for the change of f between u and v. -/
theorem match_sum (f : Bits m) (u v : n.Ω) :
    let d := M.W (up f) u + M.W (up f) v
    M.W (up f + probe) (M.atValue u d) = M.W (up f + probe) (M.atValue v 0) := by
  dsimp only
  rw [M.add, M.add, M.keep, M.keep, M.get, M.get, add_zero, add_add_cancel]

/-- The difference of two product values removes the term independent of x. -/
def act (f : Bits m) (u : n.Ω) (x : G) :=
  M.W (up f * probe) (M.atValue u x) + M.W (up f * probe) (M.atValue u 0)

theorem act_eq (f : Bits m) {u v : n.Ω}
    (e : M.base.W f u = M.base.W f v) (x : G) : M.act f u x = M.act f v x := by
  have h (y : G) := M.mulFD (up f) probe
    (((M.keep u y f).trans e).trans (M.keep v y f).symm)
    ((M.get u y).trans (M.get v y).symm)
  exact congrArg₂ (· + ·) (h x) (h 0)

theorem act_zero (f : Bits m) (u : n.Ω) : M.act f u 0 = 0 := add_self _

theorem act_add (f g : Bits m) (u : n.Ω) (x : G) :
    M.act (f + g) u x = M.act f u x + M.act g u x := by
  unfold act
  rw [show up (f + g) = up f + up g from rfl, add_mul, M.add, M.add]
  ac_rfl

theorem act_one (u : n.Ω) (x : G) : M.act 1 u x = x := by
  unfold act
  rw [show up (m := m) 1 = 1 from rfl, one_mul, M.get, M.get, add_zero]

/-- When W f is fixed, the change in W (f * b) is the action of f on the
change in W b. The two rows need not agree on any other original variable. -/
theorem difference (f b : Bits m) {u v : n.Ω} (e : M.base.W f u = M.base.W f v) :
    M.base.W (f * b) u + M.base.W (f * b) v =
      M.act f u (M.base.W b u + M.base.W b v) := by
  let x := M.W (up b) u + M.W (up b) v
  -- The shifted rows agree on f and b + Q, hence on f * b + f * Q.
  have fixed := ((M.keep u x f).trans e).trans (M.keep v 0 f).symm
  have product := M.mulFD _ _ fixed (M.match_sum b u v)
  rw [mul_add, M.add, M.add, show up f * up b = up (f * b) from rfl, M.keep, M.keep] at product
  -- At Q = 0 the two product values coincide.
  have at_zero := M.mulFD _ probe ((M.keep v 0 f).trans ((M.keep u 0 f).trans e).symm)
    ((M.get v 0).trans (M.get u 0).symm)
  rw [at_zero] at product
  change M.W (up (f * b)) u + M.W (up (f * b)) v = M.act f u x
  unfold act
  apply add_left_cancel (a := M.W (up (f * b)) u)
  rw [add_add_cancel, ← add_assoc, product, add_assoc, add_self, add_zero]

section TwoBits

variable (N : AdditiveModel (extend (extend m)) n G)

/-- Varying the first new bit measures the action defined using the second. -/
theorem probe_difference (f : Bits m) (u : n.Ω) (x y : G) :
    N.base.W (up f * probe) (N.base.atValue u x) +
    N.base.W (up f * probe) (N.base.atValue u y) = N.act (up f) u (x + y) := by
  have fixed := (N.base.keep u x f).trans (N.base.keep u y f).symm
  have h := N.difference (up f) probe fixed
  rw [N.base.get, N.base.get, N.act_eq _ (N.base.keep u x f)] at h
  exact h

theorem probe_difference_zero (f : Bits m) (u : n.Ω) (x : G) :
    N.base.W (up f * probe) (N.base.atValue u x) +
    N.base.W (up f * probe) (N.base.atValue u 0) = N.act (up f) u x := by
  simpa only [add_zero] using N.probe_difference f u x 0

/-- We compute the change of (f * g) * Q by first varying g * Q. -/
theorem act_mul (f g : Bits m) (u : n.Ω) (x : G) :
    N.act (up (f * g)) u x = N.act (up f) u (N.act (up g) u x) := by
  have fixed := (N.base.keep u x f).trans (N.base.keep u 0 f).symm
  have h := N.difference (up f) (up g * probe) fixed
  rw [← mul_assoc, N.probe_difference_zero g, N.act_eq _ (N.base.keep u x f)] at h
  exact (N.probe_difference_zero (f * g) u x).symm.trans h

/-- The change from x to y is the sum of two changes through zero. -/
theorem act_linear (f : Bits m) (u : n.Ω) (x y : G) :
    N.act (up f) u (x + y) = N.act (up f) u x + N.act (up f) u y := by
  rw [← N.probe_difference, ← N.probe_difference_zero f u x, ← N.probe_difference_zero f u y,
    add_add_add_comm, add_self, add_zero]

end TwoBits

end AdditiveModel

/-- At each row u the bit functions act by additive endomorphisms of G.
The action of f depends only on the value of W f at u. -/
structure Actions (m n : Sample) (G : Type) [BooleanGroup G] extends AdditiveModel m n G where
  op : Bits m → n.Ω → G → G
  same (f : Bits m) {u v} : W f u = W f v → ∀ x, op f u x = op f v x
  zero (f : Bits m) (u) : op f u 0 = 0
  one (u x) : op 1 u x = x
  plus (f g : Bits m) (u x) : op (f + g) u x = op f u x + op g u x
  times (f g : Bits m) (u x) : op (f * g) u x = op f u (op g u x)
  linear (f : Bits m) (u x y) : op f u (x + y) = op f u x + op f u y
  diff (f b : Bits m) {u v} : W f u = W f v →
    W (f * b) u + W (f * b) v = op f u (W b u + W b v)

def actions (M : AdditiveModel (extend (extend m)) n G) : Actions m n G where
  toAdditiveModel := M.base.base
  op f := M.act (up f)
  same f := M.act_eq (up f)
  zero f := M.act_zero (up f)
  one := M.act_one
  plus f g := M.act_add (up f) (up g)
  diff f b := M.difference (up f) (up b)
  times := M.act_mul
  linear := M.act_linear

end Matrat
