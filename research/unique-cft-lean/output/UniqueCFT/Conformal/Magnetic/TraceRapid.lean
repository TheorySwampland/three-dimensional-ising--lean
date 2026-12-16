module

public import UniqueCFT.Conformal.Magnetic.TraceCutoff
public import UniqueCFT.Conformal.Magnetic.TraceWick
public import UniqueCFT.Conformal.Magnetic.PlaneDifference
public import UniqueCFT.Analysis.Stencil.Truncate

/-!
# The logarithmic cutoff has rapid vacuum convergence

The same magnetic amplitude controls both the plane variance and the
operator height. The Gaussian bound is uniform even as this amplitude
diverges. This is enough for finite differences of any fixed order.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.WightmanAxiom Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)

include hK in
theorem Profile.standard_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ s : ℝ,
      Integrable (fun ω => exp (s * P.limit hμ (standardWindow h) ω)) μ.toMeasure ∧
      (∫ ω, exp (s * P.limit hμ (standardWindow h) ω) ∂μ.toMeasure) ≤
        exp ((s * (C * Real.sqrt (radial K h)))^2 / 2) := by
  obtain ⟨C,hC,hb⟩ := P.standardTrial_bound hμ hK
  refine ⟨C+1,by positivity,?_⟩
  intro h hh s
  rw [standardWindow_eq hh]
  obtain ⟨hi,he⟩ := P.limit_exp hμ hK (standardTrial_unit h hh).nonneg s
  refine ⟨hi, he.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (sq_le_sq.mpr ?_) two_pos.le))⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (show 0 ≤ (C+1) * Real.sqrt (radial K h) by positivity)]
  exact mul_le_mul_of_nonneg_left ((hb h hh).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)))
    (abs_nonneg _)

theorem logCutoff_rate :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ h : ℝ, 0 < h →
      ‖logCutoff P hμ hK hR h (GNS.vacuum R) - standardVector P hμ hK hR h‖ ≤
        C * Real.sqrt (radial K h) * exp (-d * (log h)^2) := by
  obtain ⟨C,hC,hb⟩ := P.standard_exp hμ hK
  refine ⟨3*C^2,1/(4*C^2),by positivity,by positivity,?_⟩
  intro h hh
  have hg := Real.sqrt_pos.mpr (TwoPoint.radial_pos hμ hK hh)
  have hL : 1 ≤ 1 + |log h| := le_add_of_nonneg_right (abs_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [logCutoff_error, logHeight]
  refine (Stencil.truncate_sq_le hC hg hL (hb h hh)).trans ?_
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) _
  exact mul_le_mul_of_nonpos_left
    ((sq_abs (log h)).ge.trans (pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_left zero_le_one) 2)) (neg_nonpos.mpr (by positivity))

theorem logCutoff_rapid :
    Stencil.Rapid (fun h => ‖logCutoff P hμ hK hR h (GNS.vacuum R) -
        standardVector P hμ hK hR h‖) := by
  obtain ⟨C,d,hC,hd,he⟩ := logCutoff_rate P hμ hK hR
  refine (UniqueCFT.Magnetic.radial_control (ν := ν) hμ hK).rapid hC.le hd ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact ⟨norm_nonneg _,he h hh⟩

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
