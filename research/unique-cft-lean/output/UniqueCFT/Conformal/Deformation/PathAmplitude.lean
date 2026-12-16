module

public import UniqueCFT.Conformal.Deformation.PathParameter
public import UniqueCFT.Conformal.Deformation.Cell
public import UniqueCFT.Conformal.Deformation.DoseWeight

/-! Uniform bounds in the actual spin unit. The cell normalization
may depend on the microscopic mesh, and its limiting value depends
on the variance probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ R w r B : ℝ} {K : CorrelationKernel} {M : ℕ → ℝ}
    {b c z x₀ : Point 2} {φ ψ dose : Point 2 → ℝ}

theorem eventually_cellScale
    (hμ : IsSubsequentialScalingLimit ν p (fun n => (M n)⁻¹) μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) :
    ∀ᶠ n in atTop, |cellScale ν p Δ r (M n)| * 8 ≤ pathWeight K := by
  filter_upwards [Spin.eventually_doseFactor (ν := ν) hμ hs hK hr] with n hn
  rw [abs_cellScale ν p Δ _ hr, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn.2) (by norm_num : (0 : ℝ) ≤ 8)).trans
    (le_max_right _ _)

theorem eventually_scaled_weight
    (hμ : IsSubsequentialScalingLimit ν p (fun n => (M n)⁻¹) μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r)
    {ρ : Measure (Point 2)} {A : Point 2 → ℝ} (hA : ∀ᵐ x ∂ρ, |A x| ≤ 8) :
    ∀ᶠ n in atTop, ∀ᵐ x ∂ρ, |cellScale ν p Δ r (M n) * A x| ≤ pathWeight K := by
  filter_upwards [eventually_cellScale (ν := ν) hμ hs hK hr] with n hn
  filter_upwards [hA] with x hx
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hn

/-- In the rescaled patch the varying magnetic weights and their
difference obey common estimates, including after arbitrary fixed
masking of the dose. -/
theorem PatchStep.eventually_amplitudes (h : PatchStep R w B z b c x₀ φ ψ)
    (hμ : IsSubsequentialScalingLimit ν p (fun n => (M n)⁻¹) μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hr : w ≤ r) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hd : DoseBound r Δ dose w x₀) :
    ∀ᶠ n in atTop,
      (∀ᵐ x ∂volume.restrict (patchRegion w r),
        |cellScale ν p Δ r (M n) * amplitude r Δ dose z b c x₀ φ x| ≤ pathWeight K) ∧
      (∀ᵐ x ∂volume.restrict (patchRegion w r),
        |cellScale ν p Δ r (M n) * amplitude r Δ dose z b c x₀ ψ x| ≤ pathWeight K) ∧
      (∀ᵐ x ∂volume.restrict (patchRegion w r),
        |cellScale ν p Δ r (M n) * amplitude r Δ dose z b c x₀ φ x -
         cellScale ν p Δ r (M n) * amplitude r Δ dose z b c x₀ ψ x| ≤
            pathWeight K * patchCost R w B b c) := by
  obtain ⟨hf, hg, hdif⟩ := h.amplitudes_ae hr hlo hhi hd
  have hr' := h.scale.width.trans_le hr
  refine (eventually_scaled_weight (ν := ν) hμ hs hK hr' hf).and
    ((eventually_scaled_weight (ν := ν) hμ hs hK hr' hg).and ?_)
  filter_upwards [eventually_cellScale (ν := ν) hμ hs hK hr'] with n hn
  have hc : |cellScale ν p Δ r (M n)| ≤ pathWeight K :=
    (le_mul_of_one_le_right (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 8)).trans hn
  filter_upwards [hdif] with x hx
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hc hx (abs_nonneg _) (pathWeight_pos K).le

end UniqueCFT.Observation.Deformation
end
