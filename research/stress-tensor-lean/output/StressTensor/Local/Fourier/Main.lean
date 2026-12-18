module

public import StressTensor.Local.Fourier.Lift
public import StressTensor.Local.Fourier.Limit

/-! Fourier response of a smooth interior observation for the actual
affine score. The entire integer sequence is used here, so the result
also applies to every sequence of increasing odd widths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {φ : RealTest}

/-- A constant response of the spin may be included alongside its
affine displacement. The continuum gain has the same sign. -/
theorem cos_gain_limit (h : IsMagneticCFTLimit ν z μ R Δ) (A : Tensor) (γ : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s : ℕ => ∫ y, Affine.score ν (Affine.domain s M) (Affine.strength ν s)
      (Affine.velocity A 0) (fun _ => γ) y * Real.cos ⟪y,sample s M φ⟫
      ∂reportLaw (Affine.prior ν (Affine.domain s M))
        (Affine.signal (Affine.domain s M) (Affine.strength ν s))) atTop
      (𝓝 (-Real.exp (-‖φ.toLp 2 volume‖^2/2) *
        pairing μ φ (wardTest 0 (field M A) φ + γ • φ))) := by
  have hn : Tendsto (fun s => ‖sample s M φ‖) atTop (𝓝 ‖φ.toLp 2 volume‖) := by
    simpa only [LinearIsometry.norm_map] using (lift_tendsto hφ).norm
  have hk := factor_tendsto h
  have ht := (((Real.continuous_exp.tendsto _).comp ((hn.pow 2).neg.div_const 2)).neg).mul
    (hk.mul (changed_pairing h.1 (field M A) γ hφ hk))
  rw [one_mul] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hs => (cos_eq ν z hs A γ hφ).symm)

/-- The Fourier coefficient with no gain. Its sine companion vanishes
exactly by `affine_sin`, without a mesh limit. -/
theorem cos_limit (h : IsMagneticCFTLimit ν z μ R Δ) (A : Tensor)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s : ℕ => ∫ y, Affine.score ν (Affine.domain s M) (Affine.strength ν s)
      (Affine.velocity A 0) 0 y * Real.cos ⟪y,sample s M φ⟫
      ∂reportLaw (Affine.prior ν (Affine.domain s M))
        (Affine.signal (Affine.domain s M) (Affine.strength ν s))) atTop
      (𝓝 (-Real.exp (-‖φ.toLp 2 volume‖^2/2) * pairing μ φ (wardTest 0 (field M A) φ))) := by
  simpa only [zero_smul, add_zero, show (fun _ : Site => (0:ℝ)) = 0 from rfl] using cos_gain_limit h A 0 hφ

end StressTensor.Local.Fourier
end
