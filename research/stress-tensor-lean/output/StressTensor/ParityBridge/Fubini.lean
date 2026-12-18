module

public import StressTensor.ParityBridge.Branch

/-! Exact finite expansion of a smoothed product before removing the
regularization. Each configuration integral is absolutely integrable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Sampling StressTensor.Separation
open StressTensor.Orbit (Seed bump smooth smoothSum)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : ℝ} {k : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (r : Seed) (s : ℝ) (hs : 0 < s)
    {d : Fin k → Fin 4} {f : Fin k → Point 2 → ℝ} (hw : ∀ i, Window (d i) R (f i))
    {u : TemperedField → ℝ} (hu : AEStronglyMeasurable u μ.toMeasure)
    {B : ℝ} (hb : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ B)

include hμ hw hu hb in
theorem integrable_smooth_branch_aux (g : Fin k → Fin 4) :
    Integrable (fun z : Config 2 k => (∏ i, f i (z i)) * (∫ ω, u ω *
      ∏ j : Fin (k*2), ω (bump r s hs (configuration z d g j)) ∂μ.toMeasure))
      (configurationVolume R k) := by
  simpa only [Function.uncurry, smoothJoint_field] using
    (integrable_smoothJoint hμ r s hs hw hu hb g).integral_prod_right

include hμ hw hu hb in
theorem integrable_smooth_product (g : Fin k → Fin 4) :
    Integrable (fun ω => u ω * ∏ i, smooth r s hs (g i) (op (g i) (d i)) R (f i) ω)
      μ.toMeasure := by
  simpa only [Function.uncurry, smoothJoint_space] using
    (integrable_smoothJoint hμ r s hs hw hu hb g).integral_prod_left

include hμ hw hu hb in
theorem integrable_smoothSum :
    Integrable (fun ω => u ω * ∏ i, smoothSum r s hs (d i) R (f i) ω) μ.toMeasure := by
  simp only [smoothSum, Fintype.prod_sum (κ := fun _ : Fin k => Fin 4), Finset.mul_sum]
  exact integrable_finsetSum _ fun g _ => integrable_smooth_product hμ r s hs hw hu hb g

theorem integrable_smooth_branch (hμ : IsSubsequentialScalingLimit ν p a μ)
    (r : Seed) (s : ℝ) (hs : 0 < s) (hw : ∀ i, Window (d i) R (f i)) (_hR : 0 < R)
    (hu : AEStronglyMeasurable u μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ B)
    (g : Fin k → Fin 4) :
    Integrable (fun z : Config 2 k => (∏ i, f i (z i)) * (∫ ω, u ω *
      ∏ j : Fin (k*2), ω (bump r s hs (configuration z d g j)) ∂μ.toMeasure))
      (configurationVolume R k) :=
  integrable_smooth_branch_aux hμ r s hs hw hu hb g

theorem integral_smoothSum (hμ : IsSubsequentialScalingLimit ν p a μ)
    (r : Seed) (s : ℝ) (hs : 0 < s) (hw : ∀ i, Window (d i) R (f i)) (_hR : 0 < R)
    (hu : AEStronglyMeasurable u μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ B) :
    (∫ ω, u ω * (∏ i, smoothSum r s hs (d i) R (f i) ω) ∂μ.toMeasure) =
      ∑ g : Fin k → Fin 4, ∫ z : Config 2 k, (∏ i, f i (z i)) *
        (∫ ω, u ω * ∏ j : Fin (k*2), ω (bump r s hs (configuration z d g j)) ∂μ.toMeasure)
          ∂configurationVolume R k := by
  simp only [smoothSum, Fintype.prod_sum (κ := fun _ : Fin k => Fin 4), Finset.mul_sum]
  rw [integral_finsetSum _ (fun g _ => integrable_smooth_product hμ r s hs hw hu hb g)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [← smoothJoint_space r s hs u d g f R]
  rw [integral_integral_swap (integrable_smoothJoint hμ r s hs hw hu hb g)]
  simp_rw [smoothJoint_field]

end StressTensor.Cone
end
