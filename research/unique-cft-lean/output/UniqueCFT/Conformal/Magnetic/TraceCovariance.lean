module

public import UniqueCFT.Conformal.Domain.TraceKernel
public import UniqueCFT.Lattice.Even.Sample.Moment
public import UniqueCFT.Lattice.TwoPoint.Profile

/-!
# Covariance at overlapping magnetic windows before scaling

Apply two limits to the same finite-mesh product. The mixed moment limit
and the square-integrable kernel limit agree even for overlapping windows.
This removes the diagonal without a dilation hypothesis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Sampling QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {f g : RealTest}

/-- A measurable extension of the axial kernel, used only at nonnegative
arguments. Its value at zero is immaterial. -/
theorem measurable_radial_abs (hK : RepresentsSeparatedMoments μ K) :
    Measurable (fun s : ℝ => radial K |s|) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  exact (radial_smooth hK).continuousOn.comp continuous_abs.continuousOn
    (fun _ hx => abs_pos.mpr hx)

theorem covariance_radial (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    (∫ z, z f * z g ∂μ.toMeasure) =
      ∫ z : Point 2 × Point 2, f z.1 * g z.2 * radial K (radius (z.2-z.1)) := by
  obtain ⟨L,hL,hf'⟩ := within_of_compact hf
  obtain ⟨D,hD,hg'⟩ := within_of_compact hg
  let R := L + D + 1
  have hR : 0 < R := by unfold R; positivity
  have hb : ∀ i : Fin 2, ∀ x, ![f,g] i x ≠ 0 → ‖x‖ + 1 ≤ R := by
    intro i x hx
    unfold R
    fin_cases i
    · linarith only [hD, le_of_not_gt (mt (hf' x) hx)]
    · linarith only [hL, le_of_not_gt (mt (hg' x) hx)]
  let Q n := floorGrid (hμ.1.1 n)
  have ht := tendsto_readout_mul (ν := ν) hμ hK hR Q Q (exactWeights f) (exactWeights g)
  have he := tendsto_readout_product hμ hK hR (fun j _ => Q j) ![f,g]
    (by intro i; fin_cases i; exact hf; exact hg) hb
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  refine (tendsto_nhds_unique he ht).trans ?_
  let F := fun z : Point 2 × Point 2 => f z.1 * g z.2 * radial K (radius (z.2-z.1))
  refine Eq.trans (b := ∫ z, F z ∂(localVolume R).prod (localVolume R)) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [ae_pair R] with z hz
    rw [limitPair, radial_pair hμ hK (sub_ne_zero.mpr hz.1.symm).symm, sub_zero]
  rw [localVolume, Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_cases hx : f z.1 = 0
  · simp [F,hx]
  by_cases hy : g z.2 = 0
  · simp [F,hy]
  exfalso
  apply hz
  constructor <;> rw [Metric.mem_closedBall, dist_zero_right]
  · linarith only [hb 0 z.1 hx]
  · linarith only [hb 1 z.2 hy]

theorem vector_inner_radial (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ⟪vector hμ f, vector hμ g⟫_ℝ =
      ∫ z : Point 2 × Point 2, f z.1 * g z.2 * radial K (radius (z.2-z.1)) := by
  rw [← covariance_radial hμ hK hf hg, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae hμ f,vector_ae hμ g] with z h₁ h₂
  rw [Real.inner_apply,h₁,h₂,mul_comm]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
