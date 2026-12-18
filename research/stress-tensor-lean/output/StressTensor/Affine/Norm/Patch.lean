module

public import StressTensor.Affine.Norm.Pad
public import StressTensor.Affine.Norm.Energy
public import StressTensor.Affine.Norm.Sum
public import StressTensor.Affine.Collision.Weight
public import StressTensor.Affine.Posterior.Main
import Mathlib.Tactic.Positivity

/-! The sole differentiated spin input at a small patch is a bound on
the tensor coefficients. The positive and inverse moments are taken
from the undifferentiated critical-state observation theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture UniqueCFT.Transfer UniqueCFT.Entropy
open ProbabilityTheory (stdGaussian)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ}
  {B T : Finset ↥D} {u : Site → Point 2} {C K : ℝ}

theorem patch_l2 (hC : 0 ≤ C) (h : PatchBound ν D b B T u C)
    (hz : ∀ i : ↥D, i ∉ B → u i = 0)
    (hQ : RpowBound ((outerLaw ν D b B T).prod (stdGaussian (Space D)))
      (conditionalDensity (posterior (prior ν D) (fun ω => select B 0 (select T (signal D b ω) 0)))
        (fun ω => select B (select T (signal D b ω) 0) 0)) 4 K)
    (hP : RpowBound ((outerLaw ν D b B T).prod (stdGaussian (Space D)))
      (conditionalDensity (outerPrior ν D b B) (innerSignal D b B)) (-8) K) :
    L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
      (score ν D b u 0) (Real.sqrt (K + K + 2*(2*C)^2)) := by
  let : IsProbabilityMeasure (outerLaw ν D b B T) :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  have ht := conditional_fourth (innerSignal D b B) (innerDirection D b B u)
    (q := outerPrior ν D b B) (measurable_posterior _ _)
    (posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D))
    (sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D)) hC h
  refine padded_score_l2 B (signal D b) (fun ω => select T (signal D b ω) 0)
    (direction D b u 0) (prior ν D) (prior_nonneg ν D) (prior_total ν D) ?_ hQ hP ht
  intro ω
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  · simp [hi, direction, record, rawDirection, change, hz i hi]

variable {l dmax : ℝ}

/-- Unweighted special case of the local spin estimate. -/
theorem patch_of_weighted (h : Collision.WeightedBound.{0} ν dmax l)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop,
      ∀ (D : Finset Site) (b : Site → ℝ),
      (∀ i, b i ^ 2 ≤ dmax / UniqueCFT.Overlap.varianceScale ν s) →
      ∀ (x : Site) (T : Finset ↥D) (v : Site → ℝ) (d : Fin 3),
        (∀ i, |v i| ≤ H * s) →
        (∀ i j, |v i - v j| ≤ H * latticeRadius (i - j)) →
        (∀ i, l * s / 2 ≤ latticeRadius (i - x) → v i = 0) →
        PatchBound ν D b (patch D s l x) T (axis v d) C := by
  obtain ⟨C, hC, h⟩ := h H hH
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with s hs
  intro D b hb x T v d hv hd hz
  let ρ := outerLaw ν D b (patch D s l x) T
  let : IsProbabilityMeasure ρ :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  simpa only [id_eq, mul_one, PatchBound, ρ] using hs D b hb x T v d hv hd hz
    ρ id (MeasurePreserving.id ρ) _ (Collision.Reweight.one ν D b s l x id)

/-- All sufficiently small radii are available before choosing the
Lipschitz constant of the partition. -/
def SmallPatch (ν : CriticalState) (dmax : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l ≤ δ → Collision.WeightedBound.{0} ν dmax l

theorem local_of_patch (hd : 0 < dmax) (h : SmallPatch ν dmax) : LocalBound ν dmax := by
  obtain ⟨δ, hδ, hw⟩ := h
  obtain ⟨r, K, hr, hr', hK, hm⟩ := Posterior.mask_moments ν hd
  let l := min δ r
  have hl : 0 < l := lt_min hδ hr
  have hlr : l ≤ r := min_le_right _ _
  refine ⟨l, hl, hlr.trans hr', fun H hH => ?_⟩
  obtain ⟨C, hC, hc⟩ := patch_of_weighted (hw l hl (min_le_left _ _)) hH
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨3 * Real.sqrt (K + K + 2*(2*C)^2), by positivity, ?_⟩
  filter_upwards [hm, hc, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/l))] with s hs ht hmin
  intro D b hb x T u hu hdiff hz
  have hs' : 1 ≤ l*s := (div_le_iff₀ hl).mp hmin |>.trans_eq (mul_comm _ _)
  obtain ⟨hQ, hP⟩ := hs D b hb l hl hlr hs' x T
  apply axis_l2
  intro d
  have hh := ht D b hb x T (fun i => u i d) d (fun i => hu i d)
    (fun i j => hdiff i j d) (fun i hi => by simp [hz i hi])
  refine patch_l2 hC.le hh ?_ hQ hP
  intro i hi
  have hi' : l*s < (latticeRadius (i.val - x) : ℝ) := lt_of_not_ge fun he =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  simp [axis, hz i.val ((half_le_self (by positivity : 0 ≤ l*s)).trans hi'.le)]

end StressTensor.Affine.Norm
end
