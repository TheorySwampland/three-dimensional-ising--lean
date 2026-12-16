module

public import UniqueCFT.Conformal.Domain.Group

/-! A compact real-time average of a vector in a strongly continuous
unitary group. Differentiation is performed on the scalar test alone.
The initial vector need not lie in the generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (U : OneParameterUnitaryGroup E)

/-- A fixed scalar test at physical time width h. -/
def window (f : ℝ → ℝ) (h : ℝ) (x : E) : E :=
  ∫ s : ℝ, f s • U.U (h * s) x

theorem norm_window (f : ℝ → ℝ) (h : ℝ) (x : E) :
    ‖window U f h x‖ ≤ (∫ s : ℝ, |f s|) * ‖x‖ := by
  unfold window
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, norm_orbit, Real.norm_eq_abs, integral_mul_const]

variable {f : ℝ → ℝ} {h : ℝ}

theorem integrable_window (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) (x : E) :
    Integrable (fun s : ℝ => f s • U.U (h * s) x) := by
  have hu : Continuous (fun s => U.U (h * s) x) :=
    (U.continuous x).comp (continuous_const.mul continuous_id)
  exact (hf.smul hu).integrable_of_hasCompactSupport
    (hc.smul_right (f' := fun s => U.U (h * s) x))

/-- The integral intertwines physical translations with translations of
the scalar kernel in rescaled coordinates. -/
theorem window_orbit (hf : Continuous f) (hc : HasCompactSupport f)
    (hh : h ≠ 0) (x : E) (t : ℝ) :
    U.U t (window U f h x) =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s => U.U (-h * s) x)) (-t / h) := by
  rw [window, ← (U.U t).integral_comp_comm (integrable_window U hf hc h x), convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have he : -h * (-t / h - s) = t + h * s := by field_simp; ring
  dsimp only
  rw [he, U.add]
  exact ((U.U t).restrictScalars ℝ).map_smul (f s) (U.U (h * s) x)

/-- Moving the derivative to the compact test costs exactly one inverse
power of the physical width. -/
theorem hasDerivAt_window (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hh : h ≠ 0) (x : E) :
    HasDerivAt (fun t => U.U t (window U f h x))
      ((-h⁻¹) • window U (deriv f) h x) 0 := by
  let g := fun s : ℝ => U.U (-h * s) x
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hg : Continuous g := (U.continuous x).comp (continuous_const.mul continuous_id)
  have hd : HasDerivAt (f ⋆[L, volume] g) (window U (deriv f) h x) (-(0 : ℝ) / h) := by
    have he : (deriv f ⋆[L, volume] g) 0 = window U (deriv f) h x := by
      simp only [convolution_def, g, zero_sub, neg_mul_neg, window]
      rfl
    simpa only [neg_zero, zero_div, he] using
      hc.hasDerivAt_convolution_left L hf (hg.locallyIntegrable (μ := volume)) 0
  have ht : HasDerivAt (fun t : ℝ => -t / h) (-h⁻¹) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' (0 : ℝ)).neg.div_const h
  simp_rw [window_orbit U hf.continuous hc hh]
  exact hd.scomp 0 ht

theorem window_mem (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hh : h ≠ 0) (x : E) : window U f h x ∈ U.generatorDomain :=
  mem_generatorDomain_of_hasDerivAt U (hasDerivAt_window U hf hc hh x)

theorem energy_window (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hh : h ≠ 0) (x : E) :
    energy U (window U f h x) = Complex.I⁻¹ • ((-h⁻¹) • window U (deriv f) h x) := by
  rw [energy, (hasDerivAt_window U hf hc hh x).deriv]

theorem norm_energy_window (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hh : 0 < h) (x : E) :
    ‖energy U (window U f h x)‖ ≤ h⁻¹ * (∫ s : ℝ, |deriv f s|) * ‖x‖ := by
  rw [energy_window U hf hc hh.ne', norm_smul, norm_inv, Complex.norm_I, inv_one, one_mul,
    norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_window U (deriv f) h x) (inv_pos.mpr hh).le

end UniqueCFT.Diamond.Domain
end
