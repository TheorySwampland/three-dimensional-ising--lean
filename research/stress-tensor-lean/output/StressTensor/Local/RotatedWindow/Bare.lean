module

public import StressTensor.Local.Bare
public import StressTensor.Primary.Rotation.Skew
public import UniqueCFT.Conformal.Radial.Mirror
import NonzeroQFT.Magnetization

/-! The two bare exterior factors have a common limit in the witness normalization, regardless of the translations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedWindow

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

open UniqueCFT (fieldCosine continuous_fieldCosine fieldCosine_eq_integral)

variable {R : ℕ → ℝ} {f : RealTest}

theorem bare_value (h : IsMagneticCFTLimit ν z μ W Δ) (hR : Tendsto R atTop atTop)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (x : ℕ → Site) :
    Tendsto (fun n => ∫ σ, Real.cos ((z (R n)⁻¹ : ℝ) *
      rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure)
        atTop (𝓝 (fieldCosine μ f)) := by
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp hR
  refine (((continuous_fieldCosine f).tendsto μ).comp (h.1.1.2.comp ht)).congr' ?_
  filter_upwards [ht.eventually h.1.1.1, hR.eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨_,hT⟩ := cosine_local z hr hf
  have hi : Continuous (fun ω : TemperedField => Real.cos (ω f)) :=
    Real.continuous_cos.comp (continuous_eval_const f)
  change IsMagnetizationAtMesh (R n)⁻¹ at hn
  simp only [Function.comp_apply, id_eq, fieldCosine_eq_integral, rescaledFieldLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [integral_map (hn.measurable_smul (z (R n)⁻¹)).aemeasurable hi.measurable.aestronglyMeasurable]
  simp only [sub_eq_add_neg]
  exact (hT.integral_translate ν (-x n)).symm

theorem bare_cosines (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2)
    (hR : Tendsto R atTop atTop) (hf : HasCompactSupport (f : Point 2 → ℝ)) (x x' : ℕ → Site) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ, Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n)) ((mirror u).pull f)) ∂ν.val.toMeasure)
          atTop (𝓝 l) := by
  refine ⟨_, bare_value h hR hf x, ?_⟩
  rw [← Primary.Rotation.rigid_cosine h (mirror u) f]
  exact bare_value h hR ((mirror u).pull_compact hf) x'

end StressTensor.Local.RotatedWindow
end
