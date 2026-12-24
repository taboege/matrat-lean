module

public import Matrat.Action
public import Mathlib.Data.Fintype.Pi

/-!
# A separating Boolean coordinate

Each action is an idempotent endomorphism, since f * f = f. With a third
independent fair bit T we can hold W (f + T) fixed while varying W f. This
shows that projections at different rows commute. It also shows that two
distinct values of W f give distinct projections.

For two rows at which the designated variable differs, we find a common
eigenvector on which its projections differ. The resulting eigenvalues are
bits. Each is a function of the corresponding variable in the competing law,
so independence is preserved.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

variable {m n : Sample} {G : Type} [BooleanGroup G]

namespace Actions

theorem local_comm (M : Actions m n G) (f g : Bits m) (u x) :
    M.op f u (M.op g u x) = M.op g u (M.op f u x) := by
  rw [← M.times, mul_comm, M.times]

variable (M : Actions (extend m) n G)

/-- The projection for an original bit f at a given row. -/
abbrev P (f : Bits m) := M.op (up f)

/-- Independence lets us combine the value of f at u and that of T at v
at a single row, where the two actions commute. -/
theorem probe_comm (f : Bits m) (u v : n.Ω) (x : G) :
    M.P f u (M.op probe v x) = M.op probe v (M.P f u x) := by
  obtain ⟨w, h, k⟩ := M.realize u (M.W probe v)
  unfold P
  rw [← M.same _ (h f), ← M.same _ k, M.local_comm, M.same _ (h f), M.same _ k]

/-- Moving g from row u to row v changes its action by a sum of two actions
of T. Each of the three terms commutes with the action of f at u. -/
theorem commute (f g : Bits m) (u v : n.Ω) (x : G) :
    M.P f u (M.P g v x) = M.P g v (M.P f u x) := by
  let d := M.W (up g) u + M.W (up g) v
  let a := M.atValue u d
  let b := M.atValue v 0
  have change_row (z : G) :
      M.P g v z = M.P g u z + M.op probe a z + M.op probe b z := by
    have same := M.same _ (M.match_sum g u v) z
    rw [M.plus, M.plus, M.same _ (M.keep u d g), M.same _ (M.keep v 0 g)] at same
    unfold P
    rw [same, add_assoc, add_self, add_zero]
  rw [change_row x, change_row (M.P f u x)]
  unfold P
  rw [M.linear, M.linear, M.local_comm (up f) (up g)]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (M.probe_comm f u a x)) (M.probe_comm f u b x)

/-- We compare the product T * f at (u, d) and (v, 0) through the intermediate
row (v, d). The first change keeps T fixed, the second keeps f fixed. -/
theorem product_change (f : Bits m) (u v : n.Ω) :
    let d := M.W (up f) u + M.W (up f) v
    M.W (probe * up f) (M.atValue u d) + M.W (probe * up f) (M.atValue v 0) =
      M.op probe (M.atValue u d) d + M.op (up f) v d := by
  let d := M.W (up f) u + M.W (up f) v
  have fixedT := M.diff probe (up f) ((M.get u d).trans (M.get v d).symm)
  have fixedF := M.diff _ probe ((M.keep v d f).trans (M.keep v 0 f).symm)
  rw [M.keep, M.keep] at fixedT
  rw [mul_comm, M.get, M.get, add_zero, M.same _ (M.keep v d f)] at fixedF
  have total := congrArg₂ (· + ·) fixedT fixedF
  rw [add_assoc, ← add_assoc (M.W _ (M.atValue v d)), add_self, zero_add] at total
  exact total

/-- At the same endpoints, f + T is fixed. Computing the change of
(f + T) * f = f + T * f in two ways shows that the projections differ on d
whenever d is nonzero. -/
theorem diagonal (f : Bits m) (u v : n.Ω) :
    let d := M.W (up f) u + M.W (up f) v
    M.P f u d + M.P f v d = d := by
  let d := M.W (up f) u + M.W (up f) v
  have fixedSum := M.diff _ (up f) (M.match_sum f u v)
  rw [add_mul, show up f * up f = up f from funext fun i => bit_mul_self _,
    M.add, M.add, M.plus, M.same _ (M.keep u d f), M.keep, M.keep, add_add_add_comm,
    M.product_change f u v] at fixedSum
  -- The action of T cancels.
  change d + (M.op probe (M.atValue u d) d + M.P f v d) =
    M.P f u d + M.op probe (M.atValue u d) d at fixedSum
  rw [add_left_comm, add_comm (M.P _ u d)] at fixedSum
  change M.P f u d + M.P f v d = d
  rw [← add_left_cancel fixedSum, add_assoc, add_self, add_zero]

theorem idempotent (f : Bits m) (u x) : M.P f u (M.P f u x) = M.P f u x := by
  unfold P
  rw [← M.times, show up f * up f = up f from funext fun _ => bit_mul_self _]

theorem complement (f : Bits m) (u x) : M.P (1 + f) u x = x + M.P f u x := by
  unfold P
  rw [show up (1 + f) = 1 + up f from rfl, M.plus, M.one]

theorem distribute (f : Bits m) (u x y) : M.P f u (x + y) = M.P f u x + M.P f u y :=
  M.linear _ _ _ _

/-- We split a separating vector x as P x + (1 + P) x. At least one summand
still separates the two source projections. It is an eigenvector of P. -/
theorem split_vector {s : Bits m} {u v : n.Ω} {x : G} (sep : M.P s u x ≠ M.P s v x)
    (f : Bits m) (w : n.Ω) :
    ∃ g, M.P s u (M.P g w x) ≠ M.P s v (M.P g w x) ∧
      (M.P f w (M.P g w x) = 0 ∨ M.P f w (M.P g w x) = M.P g w x) := by
  by_cases h : M.P s u (M.P f w x) = M.P s v (M.P f w x)
  · refine ⟨1 + f, ?_, Or.inl ?_⟩
    · rw [M.complement, M.distribute, M.distribute, h]
      exact fun e => sep (add_right_cancel e)
    · rw [M.complement, M.distribute, M.idempotent, add_self]
  · exact ⟨f, h, Or.inr (M.idempotent _ _ _)⟩

/-- We impose one eigenvector condition at a time. Commutativity preserves all
conditions imposed at earlier steps. -/
theorem eigenvector (s : Bits m) (u v : n.Ω) (ne : M.W (up s) u ≠ M.W (up s) v) :
    ∃ x, M.P s u x ≠ M.P s v x ∧ ∀ f w, M.P f w x = 0 ∨ M.P f w x = x := by
  classical
  suffices ∀ t : Finset (Bits m × n.Ω), ∃ x, M.P s u x ≠ M.P s v x ∧
      ∀ i ∈ t, M.P i.1 i.2 x = 0 ∨ M.P i.1 i.2 x = x by
    obtain ⟨x, h, k⟩ := this Finset.univ
    exact ⟨x, h, fun f w => k (f, w) (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨M.W (up s) u + M.W (up s) v, ?_, by simp⟩
    have h := M.diagonal s u v
    dsimp only at h
    intro e
    rw [e, add_self] at h
    apply ne
    apply add_left_cancel (a := M.W (up s) u)
    exact (add_self _).trans h
  | @insert i t _ ih =>
    obtain ⟨x, sep, previous⟩ := ih
    obtain ⟨f, w⟩ := i
    obtain ⟨g, still_sep, eigen⟩ := M.split_vector sep f w
    refine ⟨M.P g w x, still_sep, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact eigen
    · rw [M.commute]
      rcases previous j hj with e | e
      · exact Or.inl (by rw [e]; exact M.zero _ _)
      · exact Or.inr (by rw [e])

end Actions

/-- A map of bit functions preserving XOR, AND, the constant one and
independence. The probabilities of individual bits may change. -/
structure BitHom (m n : Sample) where
  map : Bits m → Bits n
  add (f g) : map (f + g) = map f + map g
  mul (f g) : map (f * g) = map f * map g
  one : map 1 = 1
  ind (f g) : m.Ind f g → n.Ind (map f) (map g)

def Varies {Ω A : Type} (f : Ω → A) : Prop := ∃ u v, f u ≠ f v

/-- Each bit is the eigenvalue of its projection. Two source values
remain distinct by the choice of the common eigenvector. -/
theorem Actions.toBits (M : Actions (extend m) n G) (s : Bits m) (h : Varies (M.W (up s))) :
    ∃ R : BitHom m n, Varies (R.map s) := by
  classical
  obtain ⟨u, v, h⟩ := h
  obtain ⟨x, ne, ev⟩ := M.eigenvector s u v h
  have nz : x ≠ 0 := by
    rintro rfl
    exact ne ((M.zero _ _).trans (M.zero _ _).symm)
  let Y (f : Bits m) (w : n.Ω) : Bit := if M.P f w x = 0 then 0 else 1
  -- Each eigenvalue depends only on the corresponding observed value.
  have respects (f : Bits m) (a b : n.Ω) (e : M.W (up f) a = M.W (up f) b) :
      Y f a = Y f b := by simp only [Y, Actions.P, M.same _ e]
  have plus (f g) (w) : M.P (f + g) w x = M.P f w x + M.P g w x := M.plus _ _ _ _
  have times (f g) (w) : M.P (f * g) w x = M.P f w (M.P g w x) := M.times _ _ _ _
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

/-- Three independent fair bits for the actions and two for the translations. -/
abbrev withAuxiliaryBits (m : Sample) := withMasks (extend (extend (extend m)))
abbrev source (s : Bits m) : Bits (withAuxiliaryBits m) := Mask.data (up (up (up s)))

/-- Only the designated variable needs to remain nonconstant. -/
theorem extract {A : Type} (M : Model (withAuxiliaryBits m) n A) (s : Bits m)
    (h : Varies (M.W (source s))) : ∃ R : BitHom m n, Varies (R.map s) := by
  obtain ⟨G, inst, V, e⟩ := Mask.coordinates M probe (fair_id.snd _)
  obtain ⟨u, v, h⟩ := h
  exact (actions V).toBits s ⟨u, v, fun k => h ((e _ u v).mp k)⟩

end Matrat
