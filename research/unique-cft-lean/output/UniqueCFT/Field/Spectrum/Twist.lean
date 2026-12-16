module

public import UniqueCFT.Field.Spectrum.Bound

/-! Holomorphic translation of compact frequency packets. The estimate on
the exponential remainder is uniform on the packet support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Filter MeasureTheory Asymptotics
open scoped Real InnerProductSpace ContDiff Topology FourierTransform

/-- Frequency in the convention of the Schwartz Fourier transform. -/
def frequency (p : ℝ) : ℂ := ((2 * π * p : ℝ) : ℂ) * Complex.I

def phase (z : ℂ) (p : ℝ) := Complex.exp (z * frequency p)

theorem smooth_frequency : ContDiff ℝ ∞ frequency := by
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const

theorem smooth_phase (z : ℂ) : ContDiff ℝ ∞ (phase z) :=
  (contDiff_const.mul smooth_frequency).cexp

theorem phase_contract {z : ℂ} (hz : 0 ≤ z.im) {p : ℝ} (hp : 0 ≤ p) :
    ‖phase z p‖ ≤ 1 := by
  rw [phase, Complex.norm_exp, Real.exp_le_one_iff]
  simp [frequency, Complex.mul_re, Complex.mul_im]
  positivity

def twist (f : TestLine) (hc : HasCompactSupport (f : ℝ → ℂ)) (z : ℂ) : TestLine :=
  (hc.mul_left (f := phase z)).toSchwartzMap
    ((smooth_phase z).mul (f.smooth _))

theorem twist_apply (f : TestLine) (hc : HasCompactSupport (f : ℝ → ℂ)) (z : ℂ) (t : ℝ) :
    twist f hc z t = phase z t * f t := rfl

theorem fourier_twist_real (f : TestLine) (hc : HasCompactSupport (f : ℝ → ℂ))
    (r t : ℝ) : 𝓕 (twist f hc r) t = 𝓕 f (t - r) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Real.inner_apply, smul_eq_mul, twist_apply, phase, frequency, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {f g : TestLine}

theorem packet_twist_real (U : OneParameterUnitaryGroup E)
    (hc : HasCompactSupport (f : ℝ → ℂ)) (r : ℝ) (x : E) :
    packet U (twist f hc r) x = U.U r (packet U f x) := by
  rw [packet_apply, packet_apply, ← (U.U r).integral_comp_comm (integrable_group U _ _)]
  conv_rhs => rw [← integral_sub_right_eq_self _ r]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fourier_twist_real, map_smul, ← ContinuousLinearMap.comp_apply, ← U.add,
    add_sub_cancel]

theorem packet_twist_sub (hU : PositiveSpectrum U)
    (hf : HasCompactSupport (f : ℝ → ℂ)) (hg : HasCompactSupport (g : ℝ → ℂ))
    {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    ‖packet U (twist f hf z) x - packet U (twist g hg z) x‖ ≤
      ‖packet U f x - packet U g x‖ := by
  have hsub : HasCompactSupport ((f - g : TestLine) : ℝ → ℂ) := hf.sub hg
  have hb := packet_bound hU x (g := twist f hf z - twist g hg z) hsub
    (smooth_phase z) (fun t _ => by simp [twist_apply, mul_sub]) zero_le_one
    (fun _ ht _ => phase_contract hz ht)
  simpa only [map_sub, sub_apply, one_mul] using hb

theorem packet_twist_bound (hU : PositiveSpectrum U) (hc : HasCompactSupport (f : ℝ → ℂ))
    {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    ‖packet U (twist f hc z) x‖ ≤ ‖packet U f x‖ := by
  simpa only [one_mul] using packet_bound hU x (g := twist f hc z) hc (smooth_phase z)
    (fun _ _ => rfl) zero_le_one (fun _ ht _ => phase_contract hz ht)

private theorem phase_remainder {z : ℂ} (hz : 0 ≤ z.im) {p : ℝ} (hp : 0 ≤ p)
    {M : ℝ} (hm : ‖frequency p‖ ≤ M) {h : ℂ} (hh : ‖h‖ * M ≤ 1) :
    ‖phase (z + h) p - phase z p - h * (frequency p * phase z p)‖ ≤
      (‖h‖ * M)^2 := by
  have hb : ‖h * frequency p‖ ≤ ‖h‖ * M :=
    (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  rw [show phase (z + h) p - phase z p - h * (frequency p * phase z p) =
    phase z p * (Complex.exp (h * frequency p) - 1 - h * frequency p) by
      simp only [phase, add_mul, Complex.exp_add]; ring]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_contract hz hp)).trans
    ((Complex.norm_exp_sub_one_sub_id_le (hb.trans hh)).trans (pow_le_pow_left₀ (norm_nonneg _) hb _))

theorem differentiableAt_packet_twist (hU : PositiveSpectrum U)
    (hc : HasCompactSupport (f : ℝ → ℂ)) (x : E) {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (fun w => packet U (twist f hc w) x) z := by
  let g : TestLine := (hc.mul_left (f := frequency * phase z)).toSchwartzMap
    ((smooth_frequency.mul (smooth_phase z)).mul (f.smooth _))
  suffices HasDerivAt (fun w => packet U (twist f hc w) x) (packet U g x) z from
    this.differentiableAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn smooth_frequency.continuous.continuousOn
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (n := 2) (by decide))
  refine isBigO_iff.mpr ⟨M^2 * ‖packet U f x‖, ?_⟩
  have hh : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ * M < 1 := by
    exact (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ * M < 1))
  filter_upwards [hh] with h hh
  let u := fun t => phase (z+h) t - phase z t - h * (frequency t * phase z t)
  have hu : ContDiff ℝ ∞ u := ((smooth_phase _).sub (smooth_phase _)).sub
    (contDiff_const.mul (smooth_frequency.mul (smooth_phase z)))
  have hb := packet_bound hU x (g := twist f hc (z+h) - twist f hc z - h • g) hc hu
    (fun t _ => by
      simp only [sub_apply, smul_apply, twist_apply, smul_eq_mul, u]
      change _ - _ - h * (frequency t * phase z t * f t) = _
      ring)
    (sq_nonneg (‖h‖ * M))
    (fun t ht hne => phase_remainder hz ht (hM t (subset_tsupport f hne)) hh.le)
  simp only [map_sub, map_smul, sub_apply, smul_apply] at hb
  refine hb.trans_eq ?_
  rw [norm_pow]
  ring

end UniqueCFT.GNS.Spectrum
end
