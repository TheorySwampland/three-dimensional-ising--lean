module

public import UniqueCFT.Entropy.Curve.MixedPair

/-! Lower semicontinuity of an inclusion increment for arbitrary
full probes. Two internal exhaustions are used. The first allows a
slightly enlarged probe in the negative term. The second recovers the
entire conditional increment, including an infinite charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M D : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}
    {S : Finset Site → Finset Site → ℝ} {P B Q C V Y : Set ℂ}

def IncrementLower (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P B Q C V : Set ℂ) :=
  LowerCost (fun n => increment S (N n) P B Q C V) (comparison Ω M D P B Q C V)

variable (v : Vacuum Ω) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hN : ∀ n, 0 < N n) (he : ∀ s, S s ∅ = 0)
    (hw : ComparisonWindows P B Q C V) (hp : ProbeMonotone S P B Q C V)
    (h₁ : MixedUpper S N Ω M D P B) (h₂ : MixedLower S N Ω M D Q C)
    (hi : join (M B) (D P) ≤ join (M C) (D Q)) (ha : Apart (join (M C) (D Q)) (M V))

include v hm hc hN he hw hp h₁ h₂ hi ha

theorem mixed_inside (hy : IsOpen Y) (hj : closure Y ⊆ V) :
    comparison Ω M D P B Q C Y ≤ incrementLimit S N P B Q C V := by
  have hy' := hw.bounded.subset (subset_closure.trans hj)
  have hf := (h₂ hy hy' (away_of_inside hw.probe hw.second hj)).1
  have hd := ha.mono le_rfl (hm.isotone (subset_closure.trans hj))
  rw [comparison,hf.charge_inclusion v.unit v.recovery (hm.matrix _ hy hy') hi hd]
  obtain ⟨X,hX⟩ := exists_probe_exhaustion hy
  have ht := hf.tendsto_inner_left v.unit hd.symm (hX.inner hm.isotone hc hy hy' Ω)
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (ht.sub_const _))
  exact fun n => mixed_probe_bound hN he hw hp h₁ h₂ (hX.open_set n) hy (hX.inside n) hj

theorem mixed_lower [TopologicalSpace.SeparableSpace H] :
    IncrementLower S N Ω M D P B Q C V := by
  refine ⟨.of_forall fun n => hp.nonneg (hN n),?_⟩
  obtain ⟨Y,hY⟩ := exists_probe_exhaustion hw.probe
  obtain ⟨F,hF,hF'⟩ := hY.matrices hm hc hw.probe hw.bounded
  apply le_of_tendsto' (PulseWord.Algebra.Transfers.tendsto (v.recovery.single hF') hF' hi ha)
  intro n
  exact (change_le (hF'.factor n) (hF n) _ _ _).trans
    (mixed_inside v hm hc hN he hw hp h₁ h₂ hi ha (hY.open_set n) (hY.inside n))

end UniqueCFT.Entropy.Sweep.Curve
end
