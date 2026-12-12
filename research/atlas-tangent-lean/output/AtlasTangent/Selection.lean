module

public import PositiveFourth.Common
import NonGaussianQFT.Growth

/-! Retain the future susceptibility bound on the *same* sequence as the
fourth-moment deficit. No extraction takes place after the probe is changed. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit NonzeroQFT

/-- The witness extraction of PositiveFourth.Selection with one more
projection of the balanced scale, before the scale record is forgotten. -/
theorem exists_tangent_with_decay (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw),
      FourthTangent ν N μ ∧ BubbleScales ν N ∧ SelectedPointwiseDecay ν N := by
  obtain ⟨δ, hd, hd', hrec⟩ := ν.hasSupervolumeSusceptibility
  obtain ⟨B, _, hB⟩ := exists_boxSusceptibility_quadratic_upper ν
  obtain ⟨N, hN, hr⟩ := exists_balanced_susceptibility_record (boxSusceptibility ν)
    (fun n _ => ν.boxSusceptibility_pos n) ⟨B, hB⟩ δ hd hd' hrec
  obtain ⟨C, hC, hbound⟩ := ν.exists_bubble_bound_of_record hd
  have hb (j) := hbound (N j) (hr j).1.two_le (hr j).2
  obtain ⟨d, hpos, hdef⟩ := ν.hasFourthCumulantBound.exists_probe_deficit hC
  obtain ⟨k, μ, _, hμ⟩ := ν.exists_fourthTangent_of_deficit N hN (fun j => (hr j).1) hpos
    (fun j => hdef _ (hr j).1.two_le (hb j))
  have hfuture : FutureSusceptibilitySquaredRatio ν (N ∘ k) := fun j => (hr (k j)).1.future
  exact ⟨N ∘ k, μ, hμ, ⟨fun j => (hr (k j)).1.two_le, C, hC, fun j => hb (k j)⟩,
    hfuture.selectedPointwiseDecay hμ.increasing.tendsto_atTop⟩

/-- Change only the field multiplier. Retain the joint moments, the nonzero
OS limit and the two strict fourth-order conclusions from PositiveFourth. -/
theorem changeProbe {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : FourthTangent ν N μ) (hb : BubbleScales ν N) (p : NormalizationProbe) :
    ∃ c : ℝ, 0 < c ∧ PositiveFourthLimit ν p N (μ.map (fun ω => c • ω)) := by
  obtain ⟨c, hc, h, hm, hn, hq⟩ := ht.changeUnit p
  exact ⟨c, hc, ht.increasing, h, hm, hn, hq,
    (hb.strictFourth ht).smul hc, ht.negativeSeparatedFourth.smul hc⟩

end AtlasTangent
end
