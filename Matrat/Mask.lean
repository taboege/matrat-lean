module

public import Matrat.Fair

/-!
# Common additive coordinates

We adjoin two independent fair bits R and S to the original experiment.
In the competing model the variables W R and W S may have any finite ranges.
For a bit f of the original experiment, we vary W R to keep W (f + R) fixed
as the original variables return to a reference row o. This defines a
permutation of the range of W R. A second permutation, defined using S,
lets us prove that the permutations commute by comparing entries of the
table of W (R + S).

When the original experiment has a fair bit, these permutations act
transitively. We turn the range of W R into an abelian group in which
each permutation is a translation and every element is its own inverse.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev withMasks (m : Sample) := m.prod (coin.prod coin)

namespace Mask

variable {m n : Sample} {A : Type}

abbrev R : Bits (withMasks m) := fun x => x.2.1
abbrev S : Bits (withMasks m) := fun x => x.2.2
abbrev data (b : Bits m) : Bits (withMasks m) := fun x => b x.1

variable (M : Model (withMasks m) n A)

abbrev State (b : Bits (withMasks m)) := Set.range (M.W b)
abbrev val (b : Bits (withMasks m)) (u : n.Ω) : State M b := ⟨M.W b u, u, rfl⟩

/-- A row with the original variables as in u and prescribed mask values x and y. -/
structure IsRow (u : n.Ω) (x : State M R) (y : State M S) (w : n.Ω) : Prop where
  data_eq (b : Bits m) : M.W (data b) w = M.W (data b) u
  r_eq : M.W R w = x.val
  s_eq : M.W S w = y.val

theorem joint (u : n.Ω) (x : State M R) (y : State M S) :
    ∃ w, IsRow M u x y w := by
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  obtain ⟨v, hv, hw⟩ :=
    (M.bitsInd R S ((independent coin coin).snd m)).mix a b
  obtain ⟨w, p, q⟩ := M.mix _ _ (independent m (coin.prod coin)) u v
  exact ⟨w, fun f => p (data f) (fun _ _ e => congrArg f e),
    (q R (fun _ _ e => congrArg Prod.fst e)).trans (hv.trans ha),
    (q S (fun _ _ e => congrArg Prod.snd e)).trans (hw.trans hb)⟩

def row (u : n.Ω) (x : State M R) (y : State M S) := (joint M u x y).choose

theorem row_spec (u : n.Ω) (x : State M R) (y : State M S) :
    IsRow M u x y (row M u x y) :=
  (joint M u x y).choose_spec

/-- These operations refer to sums of labels. At this stage there is no
addition on the values of W. -/
theorem sum_fd (b c : Bits (withMasks m)) {u v}
    (h : M.W b u = M.W b v) (k : M.W c u = M.W c v) :
    M.W (b + c) u = M.W (b + c) v :=
  M.fd b c _ (fun _ _ e f => congrArg₂ (· + ·) e f) h k

theorem cancel_fd (b c : Bits (withMasks m)) {u v}
    (h : M.W b u = M.W b v) (k : M.W (b + c) u = M.W (b + c) v) :
    M.W c u = M.W c v :=
  M.fd b (b + c) c (fun _ _ e f => by simp only [Pi.add_apply, e, add_right_inj] at f; exact f) h k

variable (o : n.Ω)

def table (x : State M R) (y : State M S) := M.W (R + S) (row M o x y)

theorem table_cancel (x x' : State M R) (y : State M S)
    (h : table M o x y = table M o x' y) : x = x' := by
  have e := row_spec M o x y
  have f := row_spec M o x' y
  unfold table at h
  rw [add_comm R S] at h
  exact Subtype.ext (e.r_eq.symm.trans
    ((cancel_fd M S R (e.s_eq.trans f.s_eq.symm) h).trans f.r_eq))

/-- The masked observation can always be moved to the reference fiber. -/
theorem move (p : Bits (coin.prod coin)) (hp : Fair p) (f : Bits m) (u : n.Ω) :
    ∃ v, (∀ b, M.W (data b) v = M.W (data b) o) ∧
      M.W (data f + p ∘ Prod.snd) v = M.W (data f + p ∘ Prod.snd) u := by
  obtain ⟨v, a, b⟩ := M.mix _ _ (hide f hp) o u
  exact ⟨v, fun g => a (data g) (fun _ _ e => congrArg g e), b _ (fun _ _ => id)⟩

/-- Starting at (u, x), we change the original variables to those of o while
keeping W (f + R) fixed. The new value of W R is independent of W S. -/
def shiftR (f : Bits m) (u : n.Ω) (x : State M R) : State M R :=
  val M R (move M o _ (fair_id.fst coin) f (row M u x (val M S o))).choose

def shiftS (f : Bits m) (u : n.Ω) (y : State M S) : State M S :=
  val M S (move M o _ (fair_id.snd coin) f (row M u (val M R o) y)).choose

theorem shiftR_spec (f : Bits m) (u : n.Ω) (x : State M R) (y z : State M S) :
    M.W (data f + R) (row M o (shiftR M o f u x) z) = M.W (data f + R) (row M u x y) := by
  obtain ⟨e, k⟩ := (move M o _ (fair_id.fst coin) f (row M u x (val M S o))).choose_spec
  have a := row_spec M o (shiftR M o f u x) z
  have b := row_spec M u x (val M S o)
  have c := row_spec M u x y
  exact (sum_fd M _ R ((a.data_eq f).trans (e f).symm) a.r_eq).trans
    (k.trans (sum_fd M _ R ((b.data_eq f).trans (c.data_eq f).symm) (b.r_eq.trans c.r_eq.symm)))

theorem shiftS_spec (f : Bits m) (u : n.Ω) (y : State M S) (x z : State M R) :
    M.W (data f + S) (row M o z (shiftS M o f u y)) = M.W (data f + S) (row M u x y) := by
  obtain ⟨e, k⟩ := (move M o _ (fair_id.snd coin) f (row M u (val M R o) y)).choose_spec
  have a := row_spec M o z (shiftS M o f u y)
  have b := row_spec M u (val M R o) y
  have c := row_spec M u x y
  exact (sum_fd M _ S ((a.data_eq f).trans (e f).symm) a.s_eq).trans
    (k.trans (sum_fd M _ S ((b.data_eq f).trans (c.data_eq f).symm) (b.s_eq.trans c.s_eq.symm)))

/-- Holding the S value fixed extends the defining equality of shiftR
from f + R to f + (R + S). -/
theorem shiftR_sum (f : Bits m) (u : n.Ω) (x : State M R) (y : State M S) :
    M.W (data f + (R + S)) (row M o (shiftR M o f u x) y) =
      M.W (data f + (R + S)) (row M u x y) := by
  have fixed := (row_spec M o (shiftR M o f u x) y).s_eq.trans (row_spec M u x y).s_eq.symm
  rw [← add_assoc]
  exact sum_fd M _ S (shiftR_spec M o f u x y y) fixed

/-- A shift of both arguments has the same effect on the table as a shift
of just the first argument by the sum. -/
theorem transport (f g : Bits m) (u : n.Ω) (x : State M R) (y : State M S) :
    table M o (shiftR M o f u x) (shiftS M o g u y) = table M o (shiftR M o (f + g) u x) y := by
  have h := sum_fd M _ _ (shiftR_spec M o f u x y (shiftS M o g u y))
    (shiftS_spec M o g u y x (shiftR M o f u x))
  have e : (data f + R) + (data g + S) = data (f + g) + (R + S) := by
    change _ = data f + data g + (R + S)
    ac_rfl
  rw [e] at h
  have a := row_spec M o (shiftR M o f u x) (shiftS M o g u y)
  have b := row_spec M o (shiftR M o (f + g) u x) y
  exact cancel_fd M _ _ ((a.data_eq (f + g)).trans (b.data_eq _).symm)
    (h.trans (shiftR_sum M o (f + g) u x y).symm)

/-- Evaluating a shift at any fixed x preserves precisely the fibers of W f. -/
theorem shiftR_eq_iff (f : Bits m) (u v : n.Ω) (x : State M R) :
    shiftR M o f u x = shiftR M o f v x ↔ M.W (data f) u = M.W (data f) v := by
  let y := val M S o
  have a := row_spec M u x y
  have b := row_spec M v x y
  have c := row_spec M o (shiftR M o f u x) y
  have d := row_spec M o (shiftR M o f v x) y
  constructor
  · intro e
    have h := shiftR_spec M o f u x y y
    rw [e] at h
    have k := h.symm.trans (shiftR_spec M o f v x y y)
    rw [add_comm] at k
    exact (a.data_eq f).symm.trans
      ((cancel_fd M R _ (a.r_eq.trans b.r_eq.symm) k).trans (b.data_eq f))
  · intro e
    have h := sum_fd M _ R (((a.data_eq f).trans e).trans (b.data_eq f).symm)
      (a.r_eq.trans b.r_eq.symm)
    have k := (shiftR_spec M o f u x y y).trans (h.trans (shiftR_spec M o f v x y y).symm)
    exact Subtype.ext (c.r_eq.symm.trans
      ((cancel_fd M _ R ((c.data_eq f).trans (d.data_eq f).symm) k).trans d.r_eq))

theorem shiftR_zero (u : n.Ω) (x : State M R) : shiftR M o 0 u x = x := by
  let y := val M S o
  have h := shiftR_spec M o 0 u x y y
  rw [show data (m := m) 0 = 0 from rfl, zero_add] at h
  exact Subtype.ext ((row_spec M o _ y).r_eq.symm.trans (h.trans (row_spec M u x y).r_eq))

theorem slide (g : Bits m) (u : n.Ω) (x : State M R) (y : State M S) :
    table M o x (shiftS M o g u y) = table M o (shiftR M o g u x) y := by
  simpa only [shiftR_zero, zero_add] using transport M o 0 g u x y

theorem shiftR_add (f g : Bits m) (u : n.Ω) (x : State M R) :
    shiftR M o (f + g) u x = shiftR M o g u (shiftR M o f u x) := by
  apply table_cancel M o _ _ (val M S o)
  rw [← transport, slide]

theorem table_eq (u : n.Ω) (x : State M R) (y : State M S) :
    M.W (R + S) (row M u x y) = table M o x y := by
  have a := row_spec M u x y
  have b := row_spec M o x y
  exact sum_fd M _ _ (a.r_eq.trans b.r_eq.symm) (a.s_eq.trans b.s_eq.symm)

/-- Applying the same shift in the first argument preserves equality of entries. -/
theorem respects (f : Bits m) (u : n.Ω) (x x' : State M R) (y y' : State M S)
    (e : table M o x y = table M o x' y') :
    table M o (shiftR M o f u x) y = table M o (shiftR M o f u x') y' := by
  have a := row_spec M o (shiftR M o f u x) y
  have b := row_spec M o (shiftR M o f u x') y'
  have c := row_spec M u x y
  have d := row_spec M u x' y'
  have t := (table_eq M o u x y).trans (e.trans (table_eq M o u x' y').symm)
  have sameSum := sum_fd M _ _ ((c.data_eq f).trans (d.data_eq f).symm) t
  exact cancel_fd M _ _ ((a.data_eq f).trans (b.data_eq f).symm)
    ((shiftR_sum M o f u x y).trans (sameSum.trans (shiftR_sum M o f u x' y').symm))

/-- We move the shift at v to the second argument of the table and back.
This lets us commute shifts even at different rows. -/
theorem shiftR_commute (f g : Bits m) (u v : n.Ω) (x : State M R) :
    shiftR M o f u (shiftR M o g v x) = shiftR M o g v (shiftR M o f u x) := by
  apply table_cancel M o _ _ (val M S o)
  exact (respects M o f u _ _ _ _ (slide M o g v x _).symm).trans (slide M o g v _ _)

/-- For fair f, the variables labelled R and f + R are independent, so the
shifts indexed by the rows can send a fixed x to any other value. -/
theorem shiftR_surjective (f : Bits m) (hf : Fair f) (x : State M R) :
    Function.Surjective (fun u => shiftR M o f u x) := by
  intro z
  let y := val M S o
  have hi : (withMasks m).Ind R (data f + R) :=
    (hide_left (n := coin.prod coin) hf Prod.fst).map Prod.fst id
  obtain ⟨w, a, b⟩ := (M.bitsInd _ _ hi).mix (row M o x y) (row M o z y)
  refine ⟨w, ?_⟩
  have c := row_spec M w x y
  have d := row_spec M o (shiftR M o f w x) y
  have t := row_spec M o z y
  have e := sum_fd M _ R (c.data_eq f) (c.r_eq.trans (a.trans (row_spec M o x y).r_eq).symm)
  exact Subtype.ext (d.r_eq.symm.trans ((cancel_fd M _ R ((d.data_eq f).trans (t.data_eq f).symm)
    ((shiftR_spec M o f w x y y).trans (e.trans b))).trans t.r_eq))

end Mask

/-- An abelian group whose elements are all their own inverses. -/
class BooleanGroup (G : Type) extends AddCommGroup G where
  add_self (x : G) : x + x = 0

export BooleanGroup (add_self)
attribute [simp] add_self

@[simp] theorem add_add_cancel {G : Type} [BooleanGroup G] (x y : G) : x + (x + y) = y := by
  rw [← add_assoc, add_self, zero_add]

/-- Commuting involutions taking z to each point of G act as translations.
The operation is defined by adding x to y via the shift taking z to x. -/
@[instance_reducible] def BooleanGroup.ofShifts {G : Type} (z : G) (shift : G → G → G)
    (at_zero : ∀ x, shift x z = x)
    (commute : ∀ x y w, shift x (shift y w) = shift y (shift x w))
    (invol : ∀ x w, shift x (shift x w) = w) : BooleanGroup G := by
  have comm (x y : G) : shift x y = shift y x := by
    simpa only [at_zero] using commute x y z
  have assoc (x y w : G) : shift (shift x y) w = shift x (shift y w) := by
    rw [comm _ w, commute, comm w]
  have self (x : G) : shift x x = z := by
    simpa only [at_zero] using invol x z
  let : Zero G := ⟨z⟩
  let : Add G := ⟨shift⟩
  let : Neg G := ⟨id⟩
  exact {
    zero := z
    add := shift
    neg := id
    add_assoc := assoc
    add_comm := comm
    add_zero := at_zero
    zero_add := fun x => (comm _ _).trans (at_zero x)
    neg_add_cancel := self
    add_self := self
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Common group coordinates in which XOR of labels becomes addition and
every variable indexed by a fair bit takes every value of the group. -/
structure AdditiveModel (m n : Sample) (G : Type) [BooleanGroup G] extends Model m n G where
  add (b c : Bits m) (u : n.Ω) : W (b + c) u = W b u + W c u
  full (b : Bits m) : Fair b → Function.Surjective (W b)

namespace Mask
variable {m n : Sample} {A : Type}

/-- A fair bit t supplies a translation to each point. Recoding preserves the
fibers of every variable, so it preserves nonconstancy of the designated one. -/
theorem coordinates (M : Model (withMasks m) n A) (t : Bits m) (ht : Fair t) :
    ∃ (G : Type) (_ : BooleanGroup G) (V : AdditiveModel m n G),
      ∀ f u v, V.W f u = V.W f v ↔ M.W (data f) u = M.W (data f) v := by
  let o := Classical.arbitrary n.Ω
  let G := State M R
  let z : G := val M R o
  let a (f : Bits m) (u : n.Ω) := shiftR M o f u z
  choose rep hrep using shiftR_surjective M o t ht z
  change ∀ x, shiftR M o t (rep x) z = x at hrep
  let shift (x : G) := shiftR M o t (rep x)
  have invol (x w : G) : shift x (shift x w) = w := by
    have tt : t + t = 0 := funext fun u => bit_add_self (t u)
    unfold shift
    rw [← shiftR_add, tt, shiftR_zero]
  let : BooleanGroup G := BooleanGroup.ofShifts z shift hrep
    (fun x y w => shiftR_commute M o t t (rep x) (rep y) w) invol
  -- Commutation determines each shift by where it sends the origin.
  have shift_eq (f : Bits m) (u) (x : G) : a f u + x = shiftR M o f u x := by
    rw [add_comm]
    change shiftR M o t (rep x) (shiftR M o f u z) = _
    rw [shiftR_commute, hrep]
  have eq : ∀ f u v, a f u = a f v ↔ M.W (data f) u = M.W (data f) v :=
    fun f u v => shiftR_eq_iff M o f u v z
  refine ⟨G, inferInstance, ⟨M.left.recode a eq, ?_, fun b h => shiftR_surjective M o b h z⟩, eq⟩
  intro b c u
  change shiftR M o (b + c) u z = a b u + a c u
  rw [shiftR_add, add_comm, shift_eq]

end Mask
end Matrat
