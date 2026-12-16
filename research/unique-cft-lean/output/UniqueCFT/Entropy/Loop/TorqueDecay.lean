module

public import UniqueCFT.Entropy.Loop.TorqueFlat
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A primitive for the half-disk majorant, used both for the
infinite-arm integral and for the distance to a receding cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set Real Filter MeasureTheory
open scoped Topology

def tailBound (y : ℝ) := (1+log (2+y))/(2+y)^2

def primitive (y : ℝ) := -(2+log (2+y))/(2+y)

variable {K y Y : ℝ}

theorem primitive_deriv (hy : 0 ≤ y) : HasDerivAt primitive (tailBound y) y := by
  have h : 2+y ≠ 0 := by positivity
  have hd := (hasDerivAt_id' y).const_add 2
  have hh := (((hd.log h).const_add 2).neg.div hd h)
  convert! hh using 1
  simp only [tailBound,Pi.neg_apply]
  field_simp
  ring

theorem log_ratio (a : ℝ) : Tendsto (fun y : ℝ => (a+log (2+y))/y) atTop (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)
  have he : Tendsto (fun y : ℝ => log (2+y)/y) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply,id_eq,one_mul,pow_one,add_comm 2 y,add_neg_cancel_right]
  simpa only [add_div,zero_add,id_eq] using ((tendsto_const_nhds (x := a)).div_atTop tendsto_id).add he

theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)
  have he := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)).add ht
  unfold primitive
  simpa only [Function.comp_def,id_eq,neg_div,add_div,one_mul,add_zero,pow_one,
    neg_zero] using! he.neg

theorem tailBound_nonneg (hy : 0 ≤ y) : 0 ≤ tailBound y :=
  div_nonneg (add_nonneg zero_le_one (log_nonneg (by linarith))) (sq_nonneg _)

theorem tailBound_integrable (hY : 0 ≤ Y) : IntegrableOn tailBound (Ioi Y) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hy => primitive_deriv (hY.trans hy))
    (fun _ hy => tailBound_nonneg (hY.trans (le_of_lt hy))) primitive_limit

theorem tailBound_integral (hY : 0 ≤ Y) :
    (∫ y in Ioi Y, tailBound y) = (2+log (2+Y))/(2+Y) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hy => primitive_deriv (hY.trans hy))
    (fun _ hy => tailBound_nonneg (hY.trans (le_of_lt hy))) primitive_limit,
    primitive,zero_sub,neg_div,neg_neg]

theorem half_bound (hk : 0 ≤ K) (hy : 0 ≤ y) :
    Step.rate K (y/2) + Step.rate K (y/2) ≤ 8*K*tailBound y := by
  have hl := log_le_log (show 0 < 2+y/2 by positivity) (show 2+y/2 ≤ 2+y by linarith)
  have he : Step.rate K (y/2) = 4*K*((1+log (2+y/2))/(2+y)^2) := by
    rw [Step.rate, show 1+y/2=(2+y)/2 by ring]
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hl 1) (sq_nonneg (2+y))) hk
  rw [he,tailBound]
  linarith only [hm]

theorem majorant_tail {g : ℝ → ℝ} (hg : Measurable g) (hk : 0 ≤ K) (hY : 0 ≤ Y)
    (h : ∀ y ∈ Ioi Y, |g y| ≤ Step.rate K (y/2) + Step.rate K (y/2)) :
    IntegrableOn g (Ioi Y) ∧
      (∫ y in Ioi Y, g y) ≤ 32*K*(1+log (2+Y))/(1+Y) := by
  have hu : ∀ᵐ y ∂volume.restrict (Ioi Y), ‖g y‖ ≤ 8*K*tailBound y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
      rw [Real.norm_eq_abs]
      exact (h y hy).trans (half_bound hk (hY.trans (le_of_lt hy)))
  have hi := (tailBound_integrable hY).const_mul (8*K)
  have hh := hi.mono' hg.aestronglyMeasurable hu
  refine ⟨hh,(integral_mono_ae hh hi (hu.mono fun y hy => (le_abs_self _).trans
    (by rwa [Real.norm_eq_abs] at hy))).trans ?_⟩
  rw [integral_const_mul,tailBound_integral hY,←mul_div_assoc]
  have hn := log_nonneg (by linarith : 1 ≤ 2+Y)
  refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 2+Y)).trans
    (div_le_div_of_nonneg_left (show 0 ≤ 32*K*(1+log (2+Y)) by positivity)
      (by positivity) (by linarith))
  linarith only [hk,mul_nonneg hk hn]

end UniqueCFT.Entropy.Sweep.Flux
end
