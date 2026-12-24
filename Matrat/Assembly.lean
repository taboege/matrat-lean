module

public import Matrat.Polynomial
public import Matrat.Elementary

/-!
# One implication for each real algebraic number

We start with an experiment computing a polynomial in the input bias β.
We adjoin an independent bit s of bias β and a fair bit for comparing s with
the circuit inputs. If s remains nonconstant, its new bias r satisfies the
same polynomial equation and generates a field containing α.

We then adjoin the five bits used to recover binary variables from a law on
arbitrary alphabets. The premises are precisely the elementary statements
true in this binary experiment. The conclusion says that s is constant.
-/

@[expose] public section
noncomputable section
namespace Matrat
open Sample

variable {m n : Sample} {β : ℝ} {K : Subfield ℝ}

/-- The two new coordinates are a source of bias β and a fair selector. -/
abbrev withSource (m : Sample) (h : -1 < β ∧ β < 1) := extend (m.prod (input β h))

abbrev sourceBit (m : Sample) (h : -1 < β ∧ β < 1) : Bits (withSource m h) := fun u => u.1.2

/-- In the original experiment every circuit bit is independent of the source.
The selector is independent of both. These independences imply the two bias
conditions for the restriction of R to the circuit. -/
theorem circuit_biases (h : -1 < β ∧ β < 1) (R : BitHom (withSource m h) n)
    (hs : Varies (R.map (sourceBit m h))) :
    BiasConditions R.left.left β (bias (R.map (sourceBit m h))) := by
  let s := sourceBit m h
  have source_bias : bias s = β :=
    (bias_fst (m := m.prod (input β h)) Prod.snd coin).trans
      ((bias_snd (d := input β h) id m).trans (input_bias h))
  have selector_ind := independent (m.prod (input β h)) coin
  have selector_fair : bias (m := withSource m h) probe = 0 := fair_bias (fair_id.snd _)
  have lift_bias (x : Bits m) : bias (m := withSource m h) (fun u => x u.1.1) = bias x :=
    (bias_fst (m := m.prod (input β h)) (fun u => x u.1) coin).trans (bias_fst x _)
  constructor
  · intro x hx
    exact R.map_bias_eq _ s _ hs selector_fair (selector_ind.map (fun u => x u.1) id)
      (selector_ind.map Prod.snd id) (((lift_bias x).trans hx).trans source_bias.symm)
  · intro x hx
    exact R.map_fair s _ hs ((lift_bias x).trans hx)
      (((independent m (input β h)).map x id).fst coin)

/-- Any map preserving bit operations and independence that keeps s nonconstant
forces α to belong to the field of the new experiment. -/
theorem source_experiment (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (m : Sample) (s : Bits m), Over (Subfield.closure {α}) m ∧ Varies s ∧
      ∀ (n : Sample) (R : BitHom m n), Varies (R.map s) →
        ∀ K : Subfield ℝ, Over K n → α ∈ K := by
  obtain ⟨β, p, bounds, mem, circuit, root, recover⟩ := polynomial_test α h
  obtain ⟨m, x, over, output, evaluate⟩ := circuit
  let a := Classical.arbitrary m.Ω
  refine ⟨withSource m bounds, sourceBit m bounds,
    (over.prod (over_input bounds mem)).prod (over_coin _),
    ⟨((a, 0), 0), ((a, 1), 0), zero_ne_one⟩, ?_⟩
  intro n R hs K hn
  let r := bias (R.map (sourceBit m bounds))
  have conditions := circuit_biases bounds R hs
  -- The new output has bias p(r), but it must also remain fair.
  have new_root : p r = 0 := calc
    p r = bias (R.left.left.map x) := (evaluate n _ r conditions).symm
    _ = 0 := conditions.fair x (output.trans root)
  exact recover r (bias_bounds _ hs) new_root K (bias_mem K hn _)

theorem Over.enlarge (h : Over K m) : Over K (withAuxiliaryBits m) :=
  (((h.prod (over_coin K)).prod (over_coin K)).prod (over_coin K)).prod
    ((over_coin K).prod (over_coin K))

theorem varies_iff {I : Type} (L : Law I) (s : I) :
    Varies (L.X s) ↔ ¬ L.holds ⟨{s}, {s}, ∅⟩ := by
  rw [L.fd]
  simp [Varies, Law.agree]

instance {I : Type} [Finite I] : Finite (CI I) :=
  Finite.of_injective (fun c => (c.left, c.right, c.given)) (by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp)

/-- Adjoining the five fair bits preserves nonconstancy of the source. -/
theorem varies_source {s : Bits m} (hs : Varies s) : Varies (source s) := by
  obtain ⟨u, v, ne⟩ := hs
  let lift (x : m.Ω) : (withAuxiliaryBits m).Ω := ((((x, 0), 0), 0), (0, 0))
  exact ⟨lift u, lift v, ne⟩

/-- We take all true elementary CIs as premises. Any counterexample yields a
map as in source_experiment. The original binary law is itself a counterexample
with probabilities in ℚ(α). -/
theorem assemble (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ (I : Type) (_ : Finite I) (Γ : Set (CI I)) (i : I),
      (∀ c ∈ Γ, c.elementary) ∧
      (∀ L : Law I, L.counterexample Γ i → α ∈ L.field) ∧
      ∃ L : Law I, L.binary ∧ L.counterexample Γ i ∧ L.field ≤ Subfield.closure {α} := by
  classical
  obtain ⟨m, s, over, hs, force⟩ := source_experiment α h
  let L := experiment (withAuxiliaryBits m)
  let Γ := {c : CI _ | c.elementary ∧ L.holds c}
  have witness : L.counterexample Γ (source s) :=
    ⟨fun _ hc => hc.2, (varies_iff L _).mp (varies_source hs)⟩
  have binary : L.binary := fun f => ⟨(0 : Bit), (1 : Bit), fun u => bit_cases (f u)⟩
  refine ⟨Bits (withAuxiliaryBits m), inferInstance, Γ, source s, fun _ hc => hc.1,
    ?_, L, binary, witness, ?_⟩
  · intro N hn
    have transfer := L.transfer N (fun c he hc => hn.1 c ⟨he, hc⟩)
    obtain ⟨R, hr⟩ := extract (fromLaw N transfer) s ((varies_iff N _).mpr hn.2)
    exact force _ R hr N.field (fun u => Subfield.subset_closure (Set.mem_range_self u))
  · apply Subfield.closure_le.mpr
    rintro _ ⟨u, rfl⟩
    exact over.enlarge u

end Matrat
