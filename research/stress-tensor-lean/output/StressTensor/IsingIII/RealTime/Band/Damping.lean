module

public import StressTensor.IsingIII.RealTime.Band.Absolute
public import UniqueCFT.Conformal.Spectrum.Path

/-! Exponential damping inside each spectral band, the zero-band vacuum,
and approximation in every shifted-energy graph. Both finite truncation
and positive Euclidean time can be removed in these graphs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

variable {h : ℝ} {z : ℂ}

theorem phase_norm (z : ℂ) (p : ℝ) : ‖phase z p‖ = Real.exp (-(angular p) * z.im) := by
  rw [phase, Complex.norm_exp]
  simp [frequency, angular, Complex.mul_re, Complex.mul_im]
  ring

theorem norm_continuation (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    (hz : 0 ≤ z.im) : ‖continuation hU z x‖ ≤ Real.exp (-(n : ℝ) * z.im) * ‖x‖ := by
  have he : continuation hU z x = packet U (twist (mask n) (mask_compact n) z) x := by
    simpa only [mask_fixed hU hx] using continuation_packet hU hz (mask_compact n) x
  rw [he]
  refine norm_packet hU hx (Real.exp_pos _).le fun p hp hb => ?_
  have hp' : 0 ≤ p :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg n).trans hp) Real.two_pi_pos
  rw [twist_apply, mask_one hp' hb, mul_one, phase_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) hz)

theorem norm_heat_proj (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    ‖(groupHeat hU).T h (proj U n x)‖ ≤ Real.exp (-(n : ℝ) * h) * ‖proj U n x‖ := by
  simpa only [vertical_im] using! norm_continuation hU (proj_mem U n x)
    (z := vertical h) (by simpa using hh)

theorem norm_proj_heat (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    ‖proj U n ((groupHeat hU).T h x)‖ ≤ Real.exp (-(n : ℝ) * h) * ‖proj U n x‖ := by
  rw [proj_heat hU n hh]
  exact norm_heat_proj hU n hh x

theorem proj_fixed_zero (hU : PositiveSpectrum U) (hx : ∀ t, U.U t x = x)
    (hn : n ≠ 0) : proj U n x = 0 := by
  have he : (groupHeat hU).T 1 x = x :=
    continuation_vacuum hU hx (z := vertical 1) (by simp)
  have hd := norm_proj_heat hU n zero_le_one x
  rw [he, mul_one] at hd
  have hc : Real.exp (-(n : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn))
  by_contra hn'
  exact hd.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn') hc)

theorem proj_fixed (hU : PositiveSpectrum U) (hx : ∀ t, U.U t x = x) :
    proj U 0 x = x :=
  (hasSum_proj hU x).unique (hasSum_single 0 (fun _ hn => proj_fixed_zero hU hx hn)) |>.symm

theorem fixed_mem (hU : PositiveSpectrum U) (hx : ∀ t, U.U t x = x) :
    x ∈ space U 0 :=
  Submodule.starProjection_eq_self_iff.mp (proj_fixed hU hx)

theorem heat_power (hU : PositiveSpectrum U) (hh : 0 ≤ h) (hx : SmoothVector U x) (k : ℕ) :
    (shift U)^[k] ((groupHeat hU).T h x) = (groupHeat hU).T h ((shift U)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shift,
      (heat_preserves_energy hU hh (power_smooth hx k).mem).2, shift, map_add]

theorem heat_power_tendsto (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Tendsto (fun t => (shift U)^[k] ((groupHeat hU).T t x)) (𝓝[>] 0)
      (𝓝 ((shift U)^[k] x)) := by
  refine (groupHeat_tendsto hU _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (heat_power hU ht.le hx k).symm

theorem heat_power_apply {ι : Type*} {l : Filter ι} {f : ι → ℝ} {g : ι → E}
    (hU : PositiveSpectrum U) (hf : Tendsto f l (𝓝 0)) (hp : ∀ᶠ i in l, 0 ≤ f i)
    (hs : ∀ᶠ i in l, SmoothVector U (g i)) (k : ℕ)
    (hg : Tendsto (fun i => (shift U)^[k] (g i)) l (𝓝 ((shift U)^[k] x))) :
    Tendsto (fun i => (shift U)^[k] ((groupHeat hU).T (f i) (g i))) l
      (𝓝 ((shift U)^[k] x)) := by
  have ht := tendsto_heat_apply hU le_rfl hf hp hg
  rw [(groupHeat hU).zero] at ht
  refine ht.congr' ?_
  filter_upwards [hp, hs] with i hi hi'
  exact (heat_power hU hi hi' k).symm

theorem power_sum {v : ℕ → E} (hv : ∀ i, SmoothVector U (v i)) (s : Finset ℕ) (k : ℕ) :
    (shift U)^[k] (∑ i ∈ s, v i) = ∑ i ∈ s, (shift U)^[k] (v i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, shift,
      (energy_sum (fun i => (power_smooth (hv i) k).mem) s).2, Finset.sum_add_distrib]

theorem finite_heat (hU : PositiveSpectrum U) (hh : 0 ≤ h) (x : E) (s : Finset ℕ) :
    (groupHeat hU).T h (∑ i ∈ s, lift U i h x) = ∑ i ∈ s, proj U i x := by
  simp only [map_sum, heat_lift hU _ hh]

theorem finite_smooth (hU : PositiveSpectrum U) (x : E) (s : Finset ℕ) :
    SmoothVector U (∑ i ∈ s, proj U i x) := by
  rw [← finite_heat hU zero_le_one]
  exact smooth_heat hU one_pos _

theorem finite_power_tendsto (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Tendsto (fun s : Finset ℕ => (shift U)^[k] (∑ i ∈ s, proj U i x)) atTop
      (𝓝 ((shift U)^[k] x)) := by
  refine (hasSum_proj hU ((shift U)^[k] x)).congr fun s => ?_
  simp only [power_sum (fun n => smooth hU (proj_mem U n x)), proj_power hx]

theorem range_power_tendsto (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Tendsto (fun n => (shift U)^[k] (∑ i ∈ Finset.range n, proj U i x)) atTop
      (𝓝 ((shift U)^[k] x)) := by
  refine (tendsto_proj hU ((shift U)^[k] x)).congr fun s => ?_
  simp only [power_sum (fun n => smooth hU (proj_mem U n x)), proj_power hx]

end StressTensor.IsingIII.RealTime.Band
end
