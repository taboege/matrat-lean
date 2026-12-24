module

public import Matrat.Probability

/-!
# Transferring functional dependence and independence

The binary experiment on m has a variable for every function from its rows
to the two-element field. Let a second law on n satisfy every elementary CI
true in the binary experiment. For each bit function b on m it supplies a
variable W b. The label b imposes no choice of alphabet for W b.

If X and Y are independent on m, the entire families of variables indexed by
functions of X and functions of Y are independent on n. This allows us to
combine arbitrary values of two blocks of variables in a single row.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev Bits (m : Sample) := m.Ω → Bit

/-- All binary functions together distinguish every two rows of m. -/
def experiment (m : Sample) : Law (Bits m) where
  toSample := m
  A := Bit
  X b := b
  separate u v h := by
    classical
    by_contra e
    simpa [Ne.symm e] using h (fun w => if w = u then 1 else 0)

variable {m n : Sample} {A C D E F : Type}

/-- The bit functions determined by X, indexed by their values on the support. -/
def bitFunctions (X : m.Ω → C) : Set (Bits m) := {b | ∀ x y, X x = X y → b x = b y}

/-- The two rows agree on every variable indexed by a function of X. -/
def Matches (W : Bits m → n.Ω → A) (X : m.Ω → C) (u v : n.Ω) : Prop :=
  ∀ b ∈ bitFunctions X, W b u = W b v

/-- We use two consequences of the CI premises. Functional dependence on a pair
is preserved, as is independence between functions of two independent blocks. -/
structure Model (m n : Sample) (A : Type) where
  W : Bits m → n.Ω → A
  fd (b c d : Bits m) (h : ∀ x y, b x = b y → c x = c y → d x = d y)
    {u v : n.Ω} : W b u = W b v → W c u = W c v → W d u = W d v
  ind {C D E F : Type} (X : m.Ω → C) (Y : m.Ω → D) (h : m.Ind X Y)
    (U : n.Ω → E) (V : n.Ω → F)
    (hu : ∀ u v, Matches W X u v → U u = U v)
    (hv : ∀ u v, Matches W Y u v → V u = V v) : n.Ind U V

def fromLaw (L : Law (Bits m)) (h : ∀ c, (experiment m).holds c → L.holds c) :
    Model m L.toSample L.A where
  W := L.X
  fd b c d hd u v hb hc := by
    have t : (experiment m).holds ⟨{d}, {d}, {b, c}⟩ := by
      apply ((experiment m).fd _ _).2
      intro x y e
      exact hd x y (e b (by simp)) (e c (by simp))
    apply (L.fd d {b, c}).1 (h _ t) u v
    simp [Law.agree, hb, hc]
  ind X Y hi U V hu hv := by
    let s := bitFunctions X
    let t := bitFunctions Y
    have a : (experiment m).holds ⟨s, t, ∅⟩ := by
      apply ((experiment m).uncond _ _).2
      intro f g hf hg
      obtain ⟨f, rfl⟩ := factor X f (fun x y e => hf x y (fun b hb => hb x y e))
      obtain ⟨g, rfl⟩ := factor Y g (fun x y e => hg x y (fun b hb => hb x y e))
      exact hi f g
    intro f g
    exact (L.uncond s t).1 (h _ a) _ _ (fun u v e => congrArg f (hu u v e))
      (fun u v e => congrArg g (hv u v e))

namespace Model

variable (M : Model m n A)

/-- Forgetting an independent factor preserves the two transfer rules. -/
def pull {d : Sample} (π : d.Ω → m.Ω)
    (h : ∀ {C D : Type} (X : m.Ω → C) (Y : m.Ω → D), m.Ind X Y → d.Ind (X ∘ π) (Y ∘ π))
    (N : Model d n A) : Model m n A where
  W b := N.W (b ∘ π)
  fd _ _ _ e := N.fd _ _ _ (fun x y => e (π x) (π y))
  ind X Y i U V a b := N.ind _ _ (h X Y i) U V
    (fun u v e => a u v (fun f hf => e (f ∘ π) (fun x y => hf (π x) (π y))))
    (fun u v e => b u v (fun f hf => e (f ∘ π) (fun x y => hf (π x) (π y))))

abbrev left {d : Sample} (N : Model (m.prod d) n A) : Model m n A :=
  pull Prod.fst (fun _ _ h => h.fst d) N

abbrev right {d : Sample} (N : Model (d.prod m) n A) : Model m n A :=
  pull Prod.snd (fun _ _ h => h.snd d) N

/-- Changing the labels of values preserves the model if each variable keeps
exactly the same fibers on n. -/
def recode {G : Type} (V : Bits m → n.Ω → G)
    (e : ∀ b u v, V b u = V b v ↔ M.W b u = M.W b v) : Model m n G where
  W := V
  fd b c d h u v a k := (e d u v).2 (M.fd b c d h ((e _ _ _).1 a) ((e _ _ _).1 k))
  ind X Y h U V' a b := M.ind X Y h U V'
    (fun u v p => a u v (fun f hf => (e f u v).2 (p f hf)))
    (fun u v p => b u v (fun f hf => (e f u v).2 (p f hf)))

/-- All observations indexed by functions of X, as a single tuple. -/
def obs (X : m.Ω → C) (u : n.Ω) (b : bitFunctions X) : A :=
  M.W b.val u

theorem obs_eq (X : m.Ω → C) (u v : n.Ω) : M.obs X u = M.obs X v ↔ Matches M.W X u v :=
  ⟨fun h b e => congrFun h ⟨b, e⟩, fun h => funext fun b => h b.val b.property⟩

/-- Some row combines the X observations of u with the Y observations of v. -/
theorem mix (X : m.Ω → C) (Y : m.Ω → D) (h : m.Ind X Y) (u v : n.Ω) :
    ∃ w, Matches M.W X w u ∧ Matches M.W Y w v := by
  have hi := M.ind X Y h (M.obs X) (M.obs Y)
    (fun x y => (M.obs_eq X x y).2) (fun x y => (M.obs_eq Y x y).2)
  simpa only [obs_eq] using hi.mix u v

theorem bitsInd (x y : Bits m) (h : m.Ind x y) : n.Ind (M.W x) (M.W y) :=
  M.ind x y h _ _ (fun _ _ e => e x (fun _ _ => id)) (fun _ _ e => e y (fun _ _ => id))

end Model
end Matrat
