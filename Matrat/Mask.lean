module

public import Matrat.Fair

/-!
# Common additive coordinates

For every data bit f the variable R + f compares the R alphabet at one
data value with the same alphabet at a fixed origin. Using S as a second
mask lets us move these translations across the table R + S. This proves
the group laws directly, including in the one-point case.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev padded (m : Sample) := m.prod (coin.prod coin)

namespace Mask

variable {m n : Sample} {A : Type}

abbrev R : Bits (padded m) := fun x => x.2.1
abbrev S : Bits (padded m) := fun x => x.2.2
abbrev data (b : Bits m) : Bits (padded m) := fun x => b x.1

variable (M : Model (padded m) n A)

abbrev State (b : Bits (padded m)) := Set.range (M.W b)
abbrev val (b : Bits (padded m)) (u : n.Ω) : State M b := ⟨M.W b u, u, rfl⟩

theorem joint (u : n.Ω) (x : State M R) (y : State M S) :
    ∃ w, (∀ b, M.W (data b) w = M.W (data b) u) ∧ M.W R w = x.val ∧ M.W S w = y.val := by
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
    (∀ b, M.W (data b) (row M u x y) = M.W (data b) u) ∧
    M.W R (row M u x y) = x.val ∧ M.W S (row M u x y) = y.val :=
  (joint M u x y).choose_spec

theorem sum_fd (b c : Bits (padded m)) {u v}
    (h : M.W b u = M.W b v) (k : M.W c u = M.W c v) :
    M.W (b + c) u = M.W (b + c) v :=
  M.fd b c _ (fun _ _ e f => congrArg₂ (· + ·) e f) h k

theorem cancel_fd (b c : Bits (padded m)) {u v}
    (h : M.W b u = M.W b v) (k : M.W (b + c) u = M.W (b + c) v) :
    M.W c u = M.W c v :=
  M.fd b (b + c) c (fun _ _ e f => by simp only [Pi.add_apply, e, add_right_inj] at f; exact f) h k

variable (o : n.Ω)

def table (x : State M R) (y : State M S) := M.W (R + S) (row M o x y)

theorem injective (x x' : State M R) (y : State M S)
    (h : table M o x y = table M o x' y) : x = x' := by
  have e := row_spec M o x y
  have f := row_spec M o x' y
  unfold table at h
  rw [add_comm R S] at h
  exact Subtype.ext (e.2.1.symm.trans
    ((cancel_fd M S R (e.2.2.trans f.2.2.symm) h).trans f.2.1))

/-- The masked observation can always be moved to the reference fiber. -/
theorem move (p : Bits (coin.prod coin)) (hp : Fair p) (f : Bits m) (u : n.Ω) :
    ∃ v, (∀ b, M.W (data b) v = M.W (data b) o) ∧
      M.W (data f + p ∘ Prod.snd) v = M.W (data f + p ∘ Prod.snd) u := by
  obtain ⟨v, a, b⟩ := M.mix _ _ (hide f hp) o u
  exact ⟨v, fun g => a (data g) (fun _ _ e => congrArg g e), b _ (fun _ _ => id)⟩

def tr (f : Bits m) (u : n.Ω) (x : State M R) : State M R :=
  val M R (move M o _ (fair_id.fst coin) f (row M u x (val M S o))).choose

def ts (f : Bits m) (u : n.Ω) (y : State M S) : State M S :=
  val M S (move M o _ (fair_id.snd coin) f (row M u (val M R o) y)).choose

theorem tr_spec (f : Bits m) (u : n.Ω) (x : State M R) (y z : State M S) :
    M.W (data f + R) (row M o (tr M o f u x) z) = M.W (data f + R) (row M u x y) := by
  obtain ⟨e, k⟩ := (move M o _ (fair_id.fst coin) f (row M u x (val M S o))).choose_spec
  have a := row_spec M o (tr M o f u x) z
  have b := row_spec M u x (val M S o)
  have c := row_spec M u x y
  exact (sum_fd M _ R ((a.1 f).trans (e f).symm) a.2.1).trans
    (k.trans (sum_fd M _ R ((b.1 f).trans (c.1 f).symm) (b.2.1.trans c.2.1.symm)))

theorem ts_spec (f : Bits m) (u : n.Ω) (y : State M S) (x z : State M R) :
    M.W (data f + S) (row M o z (ts M o f u y)) = M.W (data f + S) (row M u x y) := by
  obtain ⟨e, k⟩ := (move M o _ (fair_id.snd coin) f (row M u (val M R o) y)).choose_spec
  have a := row_spec M o z (ts M o f u y)
  have b := row_spec M u (val M R o) y
  have c := row_spec M u x y
  exact (sum_fd M _ S ((a.1 f).trans (e f).symm) a.2.2).trans
    (k.trans (sum_fd M _ S ((b.1 f).trans (c.1 f).symm) (b.2.2.trans c.2.2.symm)))

theorem transport (f g : Bits m) (u : n.Ω) (x : State M R) (y : State M S) :
    table M o (tr M o f u x) (ts M o g u y) = table M o (tr M o (f + g) u x) y := by
  have h := sum_fd M _ _ (tr_spec M o f u x y (ts M o g u y))
    (ts_spec M o g u y x (tr M o f u x))
  have e : (data f + R) + (data g + S) = data (f + g) + (R + S) := by
    change _ = data f + data g + (R + S)
    ac_rfl
  rw [e] at h
  have a := row_spec M o (tr M o f u x) (ts M o g u y)
  have b := row_spec M o (tr M o (f + g) u x) y
  have c := row_spec M u x y
  have k := sum_fd M _ S (tr_spec M o (f + g) u x y y) (b.2.2.trans c.2.2.symm)
  rw [add_assoc] at k
  exact cancel_fd M _ _ ((a.1 (f+g)).trans (b.1 _).symm) (h.trans k.symm)

theorem same (f : Bits m) (u v : n.Ω) (x : State M R) :
    tr M o f u x = tr M o f v x ↔ M.W (data f) u = M.W (data f) v := by
  let y := val M S o
  have a := row_spec M u x y
  have b := row_spec M v x y
  have c := row_spec M o (tr M o f u x) y
  have d := row_spec M o (tr M o f v x) y
  constructor
  · intro e
    have h := tr_spec M o f u x y y
    rw [e] at h
    have k := h.symm.trans (tr_spec M o f v x y y)
    rw [add_comm] at k
    exact (a.1 f).symm.trans
      ((cancel_fd M R _ (a.2.1.trans b.2.1.symm) k).trans (b.1 f))
  · intro e
    have h := sum_fd M _ R (((a.1 f).trans e).trans (b.1 f).symm) (a.2.1.trans b.2.1.symm)
    have k := (tr_spec M o f u x y y).trans (h.trans (tr_spec M o f v x y y).symm)
    exact Subtype.ext (c.2.1.symm.trans
      ((cancel_fd M _ R ((c.1 f).trans (d.1 f).symm) k).trans d.2.1))

theorem zero (u : n.Ω) (x : State M R) : tr M o 0 u x = x := by
  let y := val M S o
  have h := tr_spec M o 0 u x y y
  rw [show data (m := m) 0 = 0 from rfl, zero_add] at h
  exact Subtype.ext ((row_spec M o _ y).2.1.symm.trans (h.trans (row_spec M u x y).2.1))

theorem slide (g : Bits m) (u : n.Ω) (x : State M R) (y : State M S) :
    table M o x (ts M o g u y) = table M o (tr M o g u x) y := by
  simpa only [zero, zero_add] using transport M o 0 g u x y

theorem add (f g : Bits m) (u : n.Ω) (x : State M R) :
    tr M o (f + g) u x = tr M o g u (tr M o f u x) := by
  apply injective M o _ _ (val M S o)
  rw [← transport, slide]

theorem table_eq (u : n.Ω) (x : State M R) (y : State M S) :
    M.W (R + S) (row M u x y) = table M o x y := by
  have a := row_spec M u x y
  have b := row_spec M o x y
  exact sum_fd M _ _ (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm)

theorem respects (f : Bits m) (u : n.Ω) (x x' : State M R) (y y' : State M S)
    (e : table M o x y = table M o x' y') :
    table M o (tr M o f u x) y = table M o (tr M o f u x') y' := by
  have a := row_spec M o (tr M o f u x) y
  have b := row_spec M o (tr M o f u x') y'
  have c := row_spec M u x y
  have d := row_spec M u x' y'
  have h := sum_fd M _ S (tr_spec M o f u x y y) (a.2.2.trans c.2.2.symm)
  have k := sum_fd M _ S (tr_spec M o f u x' y' y') (b.2.2.trans d.2.2.symm)
  rw [add_assoc] at h k
  have t := (table_eq M o u x y).trans (e.trans (table_eq M o u x' y').symm)
  exact cancel_fd M _ _ ((a.1 f).trans (b.1 f).symm)
    (h.trans ((sum_fd M _ _ ((c.1 f).trans (d.1 f).symm) t).trans k.symm))

theorem commute (f g : Bits m) (u v : n.Ω) (x : State M R) :
    tr M o f u (tr M o g v x) = tr M o g v (tr M o f u x) := by
  apply injective M o _ _ (val M S o)
  exact (respects M o f u _ _ _ _ (slide M o g v x _).symm).trans (slide M o g v _ _)

theorem onto (f : Bits m) (hf : Fair f) (x : State M R) :
    Function.Surjective (fun u => tr M o f u x) := by
  intro z
  let y := val M S o
  have hi : (padded m).Ind R (data f + R) :=
    (hide_left (n := coin.prod coin) hf Prod.fst).map Prod.fst id
  obtain ⟨w, a, b⟩ := (M.bitsInd _ _ hi).mix (row M o x y) (row M o z y)
  refine ⟨w, ?_⟩
  have c := row_spec M w x y
  have d := row_spec M o (tr M o f w x) y
  have t := row_spec M o z y
  have e := sum_fd M _ R (c.1 f) (c.2.1.trans (a.trans (row_spec M o x y).2.1).symm)
  exact Subtype.ext (d.2.1.symm.trans ((cancel_fd M _ R ((d.1 f).trans (t.1 f).symm)
    ((tr_spec M o f w x y y).trans (e.trans b))).trans t.2.1))

end Mask

class XorGroup (G : Type) extends AddCommGroup G where
  dbl (x : G) : x + x = 0

export XorGroup (dbl)
attribute [simp] dbl

@[simp] theorem undo {G : Type} [XorGroup G] (x y : G) : x + (x + y) = y := by
  rw [← add_assoc, dbl, zero_add]

namespace Model
variable {m n : Sample} {A G : Type} (M : Model m n A)

def recode (V : Bits m → n.Ω → G)
    (e : ∀ b u v, V b u = V b v ↔ M.W b u = M.W b v) : Model m n G where
  W := V
  fd b c d h u v a k := (e d u v).2 (M.fd b c d h ((e _ _ _).1 a) ((e _ _ _).1 k))
  ind X Y h U V' a b := M.ind X Y h U V'
    (fun u v p => a u v (fun f hf => (e f u v).2 (p f hf)))
    (fun u v p => b u v (fun f hf => (e f u v).2 (p f hf)))

end Model

/-- An additive model, with full coordinates for all fair bits. -/
structure Frame (m n : Sample) (G : Type) [XorGroup G] extends Model m n G where
  add (b c : Bits m) (u : n.Ω) : W (b + c) u = W b u + W c u
  full (b : Bits m) : Fair b → Function.Surjective (W b)

namespace Mask
variable {m n : Sample} {A : Type}

theorem coordinates (M : Model (padded m) n A) (t : Bits m) (ht : Fair t) :
    ∃ (G : Type) (_ : XorGroup G) (V : Frame m n G),
      ∀ f u v, V.W f u = V.W f v ↔ M.W (data f) u = M.W (data f) v := by
  let o := Classical.arbitrary n.Ω
  let G := State M R
  let z : G := val M R o
  let a (f : Bits m) (u : n.Ω) := tr M o f u z
  choose rep hrep using onto M o t ht z
  change ∀ x, tr M o t (rep x) z = x at hrep
  let op (x : G) := tr M o t (rep x)
  have law (f : Bits m) (u) (x : G) : op (a f u) x = tr M o f u x := by
    calc
      _ = op (a f u) (tr M o t (rep x) z) := congrArg _ (hrep x).symm
      _ = tr M o t (rep x) (a f u) := by
        unfold op
        rw [commute M o t t, hrep]
      _ = tr M o f u x := by unfold a; rw [commute, hrep]
  have unit (x : G) : op x z = x := hrep x
  have comm (x y : G) : op x y = op y x := by
    calc
      _ = op x (op y z) := congrArg _ (unit y).symm
      _ = op y (op x z) := commute M o t t _ _ z
      _ = op y x := congrArg _ (unit x)
  have assoc (x y w : G) : op (op x y) w = op x (op y w) := by
    rw [comm _ w, show op w (op x y) = op x (op w y) from commute M o t t _ _ y, comm w]
  have self (x : G) : op x x = z := by
    have tt : t + t = 0 := funext fun u => twice (t u)
    calc
      _ = tr M o t (rep x) (tr M o t (rep x) z) := congrArg (op x) (unit x).symm
      _ = z := by rw [← add, tt, zero]
  let : Zero G := ⟨z⟩
  let : Add G := ⟨op⟩
  let : Neg G := ⟨id⟩
  let : XorGroup G := {
    zero := z
    add := op
    neg := id
    add_assoc := assoc
    add_comm := comm
    add_zero := unit
    zero_add := fun x => (comm _ _).trans (unit x)
    neg_add_cancel := self
    dbl := self
    nsmul := nsmulRec
    zsmul := zsmulRec }
  have eq : ∀ f u v, a f u = a f v ↔ M.W (data f) u = M.W (data f) v :=
    fun f u v => same M o f u v z
  refine ⟨G, inferInstance, ⟨M.left.recode a eq, ?_, fun b h => onto M o b h z⟩, eq⟩
  intro b c u
  change tr M o (b + c) u z = op (a b u) (a c u)
  rw [add, comm, law]

end Mask
end Matrat
