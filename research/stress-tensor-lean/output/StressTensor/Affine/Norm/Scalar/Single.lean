module

public import StressTensor.Affine.Norm.Scalar.Main
public import StressTensor.Affine.Norm.Scalar.Interface
import StressTensor.Affine.Norm.Pad
import StressTensor.Affine.Norm.Energy
import StressTensor.Affine.Posterior.Main
import Mathlib.Tactic.Positivity

/-! A scalar perturbation of size at most one on a small cube has a
mesh-independent root mean square cost under every physical mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture UniqueCFT.Transfer
open UniqueCFT.Overlap (varianceScale)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def SingleBound (ν : CriticalState) (d : ℝ) : Prop :=
  ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (D : Finset Site) (b : Site → ℝ), (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
    ∀ (x : Site) (T : Finset ↥D) (γ : Site → ℝ),
      (∀ i, |γ i| ≤ 1) →
      (∀ i, l * s / 2 ≤ latticeRadius (i - x) → γ i = 0) →
      L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
        (score ν D b 0 γ) C

theorem single_bound (ν : CriticalState) {d : ℝ} (hd : 0 < d) : SingleBound ν d := by
  obtain ⟨δ, hδ, hh⟩ := bounded.{0} ν d hd
  obtain ⟨r, K, hr, _, hK, hm⟩ := Posterior.mask_moments ν hd
  let l := min δ r
  have hl : 0 < l := lt_min hδ hr
  obtain ⟨C, hC, h⟩ := hh l hl (min_le_left _ _) 1 one_pos
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨l, Real.sqrt (K + K + 2*(2*C)^2), hl, by positivity, ?_⟩
  filter_upwards [h, hm, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/l))] with s hs hm' hs'
  intro D b hb x T γ hγ hz
  let B := patch D s l x
  let ρ := outerLaw ν D b B T
  let : IsProbabilityMeasure ρ :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  have hls : 1 ≤ l*s := ((div_le_iff₀ hl).mp hs').trans_eq (mul_comm _ _)
  obtain ⟨hQ, hP⟩ := hm' D b hb l hl (min_le_right _ _) hls x T
  have hc : CoefficientBound ρ (outerPrior ν D b B) (innerSignal D b B)
      (fun ω => select B (direction D b 0 γ ω) 0) C := by
    simpa only [id_eq, mul_one, ρ, B] using hs D b hb x T γ hγ hz
      ρ id (MeasurePreserving.id ρ) _ (Collision.Reweight.one ν D b s l x id)
  have ht := conditional_fourth (innerSignal D b B)
    (fun ω => select B (direction D b 0 γ ω) 0)
    (q := outerPrior ν D b B) (measurable_posterior _ _)
    (posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D))
    (sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D)) hC.le hc
  refine padded_score_l2 B (signal D b) (fun ω => select T (signal D b ω) 0)
    (direction D b 0 γ) (prior ν D) (prior_nonneg ν D) (prior_total ν D) ?_ hQ hP ht
  intro ω
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  · have he : l*s < (latticeRadius (i.val - x) : ℝ) := lt_of_not_ge fun he =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have h0 := hz i.val ((half_le_self (by positivity : 0 ≤ l*s)).trans he.le)
    simp [hi, direction, record, rawDirection, change, h0]

end StressTensor.Affine.Norm.Scalar
end
