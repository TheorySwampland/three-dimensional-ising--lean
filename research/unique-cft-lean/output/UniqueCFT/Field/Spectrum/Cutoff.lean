module

public import UniqueCFT.Field.Spectrum.Product
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A fixed smooth frequency cutoff, dilated to exhaust the real line.
The corresponding time averages converge strongly to the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory FourierTransform Filter
open scoped FourierTransform SchwartzMap ContDiff Real Topology

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def base : TestLine :=
  let g := fun t => ((bump t : ℝ) : ℂ)
  have hc : HasCompactSupport g :=
    bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem compact_base : HasCompactSupport (base : ℝ → ℂ) :=
  bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

private theorem base_zero : base 0 = 1 := by
  change (↑(bump 0) : ℂ) = 1
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le),
    Complex.ofReal_one]

def cutoff (n : ℕ) : TestLine :=
  have hc : HasCompactSupport (fun t => base (width n * t)) :=
    compact_base.comp_homeomorph (Homeomorph.mulLeft₀ (width n) (width_pos n).ne')
  hc.toSchwartzMap ((base.smooth _).comp (contDiff_const.mul contDiff_id))

theorem compact_cutoff (n : ℕ) : HasCompactSupport (cutoff n : ℝ → ℂ) :=
  compact_base.comp_homeomorph (Homeomorph.mulLeft₀ (width n) (width_pos n).ne')

private theorem fourier_cutoff (n : ℕ) (s : ℝ) :
    𝓕 (cutoff n) (width n * s) = (width n)⁻¹ • 𝓕 base s := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe,
    Real.fourier_eq', ← abs_of_pos (inv_pos.mpr (width_pos n)),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Real.inner_apply, ← mul_assoc (width n) t s, mul_left_comm t (width n)]
  rfl

private theorem base_integral : (∫ t : ℝ, 𝓕 base t) = 1 := by
  have h := base_zero
  conv_lhs at h =>
    rw [← fourierInv_fourier_eq (F := TestLine) base, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E)

private theorem packet_cutoff (n : ℕ) (x : E) :
    packet U (cutoff n) x =
      ∫ t : ℝ, 𝓕 base t • U.U (width n * t) x := by
  have h := Measure.integral_comp_mul_left
    (fun s : ℝ => 𝓕 (cutoff n) s • U.U s x) (width n)
  simp only [fourier_cutoff, smul_assoc, integral_smul, abs_of_pos (inv_pos.mpr (width_pos n))]
    at h
  exact (smul_right_injective E (inv_pos.mpr (width_pos n)).ne' h).symm

theorem packet_tendsto (x : E) :
    Tendsto (fun n => packet U (cutoff n) x) atTop (𝓝 x) := by
  simp_rw [packet_cutoff]
  have he : (∫ t : ℝ, 𝓕 base t • x) = x := by
    rw [integral_smul_const, base_integral, one_smul]
  conv_rhs => rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖𝓕 base t‖ * ‖x‖)
    (fun n => ((𝓕 base).continuous.smul
      ((U.continuous x).comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ((𝓕 base).integrable.norm.mul_const _) (fun n => ?_) ?_
  · exact Eventually.of_forall fun t => by simp [norm_smul, norm_group]
  refine Eventually.of_forall fun t => ?_
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => width n * t) atTop (𝓝 0) := by simpa using hw.mul_const t
  simpa only [Function.comp_apply, U.zero, one_apply_eq_self] using
    (((U.continuous x).tendsto 0).comp ht).const_smul (𝓕 base t)

end UniqueCFT.GNS.Spectrum
end
