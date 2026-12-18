module

public import StressTensor.Affine.Norm.Change
public import StressTensor.Local.Rotate

/-! A finite patch is exposed with a coordinate switch on two independent
Gaussian reports. No subspace identification is needed, even on a patch
meeting the edge of the observed set. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open Local (liftPair fullSplit)
open ProbabilityTheory (stdGaussian)
open Translation (IntegralBound)

variable {D : Finset Site} (B : Finset ↥D) (S U V : State D → Space D)

theorem lifted_exterior :
    exterior (switchIsometry Bᶜ) (liftPair S) = fun i => select B 0 (S i) := by
  funext i
  change select Bᶜ (S i) 0 = _
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

theorem lifted_interior :
    interiorSignal (switchIsometry Bᶜ) (liftPair S) = fun i => select B (S i) 0 := by
  funext i
  change select Bᶜ 0 (S i) = _
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

variable (p : State D → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem drop_padding {C : ℝ}
    (h : L2Bound (Local.reportLaw p (liftPair U))
      (Local.score p (liftPair S) (liftPair V)) C) :
    L2Bound (Local.reportLaw p U) (Local.score p S V) C := by
  have ht : MeasurePreserving (Local.retained (fullSplit D)) (Local.reportLaw p (liftPair U))
      (Local.reportLaw p U) :=
    measurePreserving_exterior (fullSplit D) p (liftPair U) hp h1
  have hf := (Local.continuous_score p S V hp h1).measurable
  have hm := Local.memLp_report p U hp h1 (Local.score p S V) hf
    (fun i => Local.score_shift_memLp p S V hp h1 (U i))
  apply L2Bound.of_integral_le hm h.nonneg
  have he : (∫ y, Local.score p S V y ^ 2 ∂Local.reportLaw p U) =
      ∫ y, Local.score p S V (Local.retained (fullSplit D) y) ^ 2 ∂Local.reportLaw p (liftPair U) := by
    rw [← ht.map_eq]
    exact integral_map ht.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable
  rw [he]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h.integral_le
  filter_upwards with y
  exact congrArg (fun a : ℝ => a ^ 2) (Local.score_project (fullSplit D) p
    (liftPair S) (liftPair V) (fun _ => rfl) (fun _ => rfl) y).symm

/-- Local second moment under an arbitrary actual signal law U, with
unmasked model S and tangent V supported on B. -/
theorem padded_score_l2 {A K C : ℝ}
    (hV : ∀ i, select B 0 (V i) = 0)
    (hQ : RpowBound ((Local.reportLaw p (fun i => select B 0 (U i))).prod (stdGaussian (Space D)))
      (conditionalDensity (posterior p (fun i => select B 0 (U i)))
        (fun i => select B (U i) 0)) 4 A)
    (hD : RpowBound ((Local.reportLaw p (fun i => select B 0 (U i))).prod (stdGaussian (Space D)))
      (conditionalDensity (posterior p (fun i => select B 0 (S i)))
        (fun i => select B (S i) 0)) (-8) K)
    (hT : IntegralBound ((Local.reportLaw p (fun i => select B 0 (U i))).prod (stdGaussian (Space D)))
      (fun z => conditionalTangent (posterior p (fun i => select B 0 (S i)))
        (fun i => select B (S i) 0) (fun i => select B (V i) 0) z ^ 4) C) :
    L2Bound (Local.reportLaw p U) (Local.score p S V) (Real.sqrt (A + K + 2*C)) := by
  apply drop_padding S U V p hp h1
  apply split_score_l2 (switchIsometry Bᶜ) p (liftPair S) (liftPair U) (liftPair V) hp h1
  · rw [lifted_exterior]
    exact hV
  · rw [reference, interiorDensity, lifted_interior, lifted_exterior]
    exact hQ
  · rw [reference, interiorDensity, lifted_interior, lifted_exterior, lifted_exterior]
    exact hD
  · rw [reference, lifted_exterior, lifted_exterior, lifted_interior, lifted_interior]
    exact hT

end StressTensor.Affine.Norm
end
