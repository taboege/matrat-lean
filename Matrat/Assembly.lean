module

public import Matrat.Polynomial
public import Matrat.Elementary

/-! Assembly of the implication and the binary counterexample. -/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

variable {m n : Sample} {β : ℝ} {K : Subfield ℝ}

/-- One independent source and a common comparison selector suffice. -/
abbrev setup (m : Sample) (h : -1 < β ∧ β < 1) := extend (m.prod (input β h))

abbrev anchor (m : Sample) (h : -1 < β ∧ β < 1) : Bits (setup m h) := fun u => u.1.2

theorem calibrate (h : -1 < β ∧ β < 1) (R : Reading (setup m h) n)
    (hs : Varies (R.Y (anchor m h))) :
    Calibrated R.left.left β (bias (R.Y (anchor m h))) := by
  let s := anchor m h
  have a : bias s = β :=
    (bias_fst (m := m.prod (input β h)) Prod.snd coin).trans
      ((bias_snd (d := input β h) id m).trans (input_bias h))
  have i := independent (m.prod (input β h)) coin
  have e : bias (m := setup m h) probe = 0 := fair_bias (fair_id.snd _)
  have k (x : Bits m) : bias (m := setup m h) (fun u => x u.1.1) = bias x :=
    (bias_fst (m := m.prod (input β h)) (fun u => x u.1) coin).trans (bias_fst x _)
  constructor
  · intro x ex
    exact R.equal _ s _ hs e (i.map (fun u => x u.1) id) (i.map Prod.snd id)
      (((k x).trans ex).trans a.symm)
  · intro x ex
    exact R.fair s _ hs ((k x).trans ex) (((independent m (input β h)).map x id).fst coin)

theorem compute (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (m : Sample) (s : Bits m), Over (Subfield.closure {α}) m ∧ Varies s ∧
      ∀ (n : Sample) (R : Reading m n), Varies (R.Y s) →
        ∀ K : Subfield ℝ, Over K n → α ∈ K := by
  obtain ⟨β,p,b,e,⟨m,x,w,eq,calc_bias⟩,root,force⟩ := test α h
  let a := Classical.arbitrary m.Ω
  refine ⟨setup m b, anchor m b, (w.prod (over_input b e)).prod (over_coin _),
    ⟨((a,0),0), ((a,1),0), zero_ne_one⟩, ?_⟩
  intro n R hs K hn
  have c := calibrate b R hs
  have r := (calc_bias n _ _ c).symm.trans (c.fair x (eq.trans root))
  exact force _ (bias_bounds _ hs) r K (bias_mem K hn _)

theorem Over.enlarge (h : Over K m) : Over K (enlarged m) :=
  (((h.prod (over_coin K)).prod (over_coin K)).prod (over_coin K)).prod
    ((over_coin K).prod (over_coin K))

theorem varies_iff {I : Type} (L : Law I) (s : I) :
    Varies (L.X s) ↔ ¬ L.holds ⟨{s},{s},∅⟩ := by
  rw [L.fd]
  simp [Varies, Law.agree]

instance {I : Type} [Finite I] : Finite (CI I) :=
  Finite.of_injective (fun c => (c.left,c.right,c.given)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp)

theorem assemble (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (i : I),
      (∀ c ∈ Γ, c.elementary) ∧
      (∀ L : Law I, L.counterexample Γ i → α ∈ L.field) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ i ∧ L.field ≤ Subfield.closure {α} := by
  classical
  obtain ⟨m,s,w,hs,force⟩ := compute α h
  let L := experiment (enlarged m)
  let Γ := {c : CI _ | c.elementary ∧ L.holds c}
  refine ⟨Bits (enlarged m), inferInstance, Γ, source s, fun _ e => e.1,
    ?_, L, ?_, ⟨fun _ e => e.2, ?_⟩, ?_⟩
  · intro N hn
    let a := fromLaw N (L.transfer N (fun c he hc => hn.1 c ⟨he,hc⟩))
    obtain ⟨R, hr⟩ := extract a s ((varies_iff N _).mpr hn.2)
    exact force _ R hr N.field (fun u => Subfield.subset_closure (Set.mem_range_self u))
  · exact fun f => ⟨(0 : B), (1 : B), fun u => bit (f u)⟩
  · apply (varies_iff L _).mp
    obtain ⟨u,v,e⟩ := hs
    exact ⟨((((u,0),0),0),(0,0)), ((((v,0),0),0),(0,0)), e⟩
  · exact Subfield.closure_le.mpr (by rintro _ ⟨u,rfl⟩; exact w.enlarge u)

end Matrat
