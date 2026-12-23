module

public import Matrat.Probability

/-!
# The positive CI theory of a binary experiment

We use every bit function as a variable. For a tuple X, its binary functions
form a tuple of indices. Matching that tuple in another realization suffices
to transfer independence, including independence of whole blocks.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

abbrev Bits (m : Sample) := m.Ω → B

def experiment (m : Sample) : Law (Bits m) where
  toSample := m
  A := B
  X b := b
  separate u v h := by
    classical
    by_contra e
    simpa [Ne.symm e] using h (fun w => if w = u then 1 else 0)

variable {m n : Sample} {A C D E F : Type}

def Matches (W : Bits m → n.Ω → A) (X : m.Ω → C) (u v : n.Ω) : Prop :=
  ∀ b, (∀ x y, X x = X y → b x = b y) → W b u = W b v

/-- Only two kinds of consequences of the premises are needed. -/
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
    have t : (experiment m).holds ⟨{d},{d},{b,c}⟩ := by
      apply ((experiment m).fd _ _).2
      intro x y e
      exact hd x y (e b (by simp)) (e c (by simp))
    apply (L.fd d {b,c}).1 (h _ t) u v
    simp [Law.agree, hb, hc]
  ind X Y hi U V hu hv := by
    let s := {b : Bits m | ∀ x y, X x = X y → b x = b y}
    let t := {b : Bits m | ∀ x y, Y x = Y y → b x = b y}
    have a : (experiment m).holds ⟨s,t,∅⟩ := by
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

def obs (X : m.Ω → C) (u : n.Ω) (b : {b : Bits m // ∀ x y, X x = X y → b x = b y}) :=
  M.W b.val u

theorem obs_eq (X : m.Ω → C) (u v : n.Ω) : M.obs X u = M.obs X v ↔ Matches M.W X u v :=
  ⟨fun h b e => congrFun h ⟨b,e⟩, fun h => funext fun b => h b.val b.property⟩

theorem mix (X : m.Ω → C) (Y : m.Ω → D) (h : m.Ind X Y) (u v : n.Ω) :
    ∃ w, Matches M.W X w u ∧ Matches M.W Y w v := by
  have hi := M.ind X Y h (M.obs X) (M.obs Y)
    (fun x y => (M.obs_eq X x y).2) (fun x y => (M.obs_eq Y x y).2)
  simpa only [obs_eq] using hi.mix u v

theorem bitsInd (x y : Bits m) (h : m.Ind x y) : n.Ind (M.W x) (M.W y) :=
  M.ind x y h _ _ (fun _ _ e => e x (fun _ _ => id)) (fun _ _ e => e y (fun _ _ => id))

end Model
end Matrat
