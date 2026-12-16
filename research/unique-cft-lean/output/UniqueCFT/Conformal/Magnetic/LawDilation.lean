module

public import UniqueCFT.Conformal.Magnetic.LawMoment
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! Homogeneous separated kernels give the exact dilation law for
compactly smeared moments, including the Jacobian of the full product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ} {r Δ : ℝ}

theorem compact_dilateTest (hr : 0 < r) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(dilateTest r hr f) := by
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  exact hf.comp_homeomorph e.toHomeomorph

private theorem jacobian (hr : 0 < r) (Δ : ℝ) (n : ℕ) :
    r ^ Module.finrank ℝ (Config 2 n) * (r ^ (Δ - 3)) ^ n =
      (r⁻¹) ^ (-(n:ℝ)*Δ) := by
  have hd : Module.finrank ℝ (Config 2 n) = n * 3 := by
    simp [Config, Point, Module.finrank_pi_fintype]
  rw [hd, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast r (n * 3),
    ← Real.rpow_add hr, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  push_cast
  congr 1
  ring

/-- The off-diagonal hypothesis is used only on the full-measure set
of injective configurations. -/
theorem compact_moment_dilation (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r)
    (h : ∀ x : Config 2 n, Function.Injective x →
      K n (r⁻¹ • x) = (r⁻¹) ^ (-(n:ℝ)*Δ) * K n x)
    (f : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    mixedMoment μ (fun i => dilateTest r hr (f i)) =
      (r ^ (Δ - 3)) ^ n * mixedMoment μ f := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  let g := fun x => productWeight f (r • x) * K n x
  have he : (∫ x, g (r⁻¹ • x)) =
      ∫ x, (r⁻¹) ^ (-(n:ℝ)*Δ) * (productWeight f x * K n x) := by
    apply integral_congr_ae
    filter_upwards [ae_injective_config n] with x hx
    dsimp only [g]
    rw [smul_inv_smul₀ hr.ne',h x hx,mul_left_comm]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,smul_eq_mul,
    integral_const_mul,← jacobian hr Δ n,mul_assoc] at he
  rw [mixedMoment_eq_kernel hμ hK _ (fun i => compact_dilateTest hr (hc i)),
    mixedMoment_eq_kernel hμ hK f hc]
  exact mul_left_cancel₀ (pow_pos hr _).ne' he

end UniqueCFT.Magnetic
end
