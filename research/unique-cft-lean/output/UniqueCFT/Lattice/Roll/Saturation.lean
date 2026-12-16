module

public import UniqueCFT.Entropy.Roll.Secant
public import UniqueCFT.Lattice.Inner.Saturation.Reading
public import UniqueCFT.Entropy.Inner.Saturation.Equality
public import UniqueCFT.Selection.PotentialWeight

/-! Along the actual saturated lattice sequence the retained secant
recovers the mean angular loss uniformly for all sufficiently short arms
after taking the large-scale limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Saturation
open Selection MeasureTheory Filter Set Real QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {α δ A B v g : ℝ} {t e : ℕ → ℝ}
    {w : ℕ → ℝ → ℝ} {q : ℝ → ℝ → ℝ}

private theorem mean_converges {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℕ → ℝ → ℝ} {b : ℝ} (hi : ∀ j, Integrable (f j) μ)
    (ht : Tendsto (fun j => ∫ u, |f j u - b| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u, f j u ∂μ) atTop (𝓝 b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro j
  have he : (∫ u, f j u - b ∂μ) = (∫ u, f j u ∂μ) - b := by
    rw [integral_sub (hi j) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← he, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs

/-- Finite secant loss measured at a given time shift. -/
def deficit (ν : CriticalState) (w : ℝ → ℝ) (t v u : ℝ) :=
  maskedSlope ν w (t+u) - armLimit (maskedArms ν w (t+u)) (2*v) / (2*v)

theorem deficit_nonneg (ν : CriticalState) {w : ℝ → ℝ} {e : ℝ}
    (hm : Mask (angleMask w) e) (hv : 0 < v) (t u : ℝ) :
    0 ≤ deficit ν w t v u :=
  sub_nonneg.mpr ((maskedArms_law ν hm _).ratio_le_slope (mul_pos two_pos hv))

theorem deficit_integrable (ν : CriticalState) {w : ℝ → ℝ} {e : ℝ}
    (hm : Mask (angleMask w) e) (hα : 0 < α) (hv : 0 < v) (t : ℝ) :
    Integrable (deficit ν w t v) (timeMeasure α) := by
  have hi := maskedSlope_integrable ν hm hα t
  exact hi.sub ((maskedArms_family ν hm t).integrable_secant hi (mul_pos two_pos hv))

variable (hm : ∀ j, Mask (angleMask (w j)) (e j)) (hα : 0 < α)
    (hs : Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) q)

include hm hα hs

theorem deficit_limit (hv : 0 < v) :
    Tendsto (fun j => ∫ u, deficit ν (w j) (t j) v u ∂timeMeasure α) atTop
      (𝓝 (armSlope q - armLimit q (2*v)/(2*v))) := by
  let := timeMeasure.probability hα
  have hu := mul_pos two_pos hv
  have hi (j : ℕ) := maskedSlope_integrable ν (hm j) hα (t j)
  have hj (j : ℕ) := (maskedArms_family ν (hm j) (t j)).integrable_limit (hi j) hu
  have ht := (mean_converges hi hs.slope).sub
    ((mean_converges hj (hs.excess _ hu)).div_const (2*v))
  refine ht.congr fun j => ?_
  rw [show deficit ν (w j) (t j) v = fun u => maskedSlope ν (w j) (t j+u) -
       armLimit (maskedArms ν (w j) (t j+u)) (2*v) / (2*v) from rfl,
    integral_sub (hi j) ((hj j).div_const _), integral_div]

theorem deficit_small (hq : ArmLaw q g) (hδ : 0 < δ) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      (∫ u, deficit ν (w j) (t j) v u ∂timeMeasure α) ≤ δ := by
  have hi : Tendsto (fun u : ℝ => 2*u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hx : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa only [mul_zero] using hx.const_mul 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos two_pos hu
  have hu := (hq.tendsto_slope.comp hi).const_sub (armSlope q)
  rw [sub_self] at hu
  filter_upwards [self_mem_nhdsWithin, hu.eventually_lt_const hδ] with v hv hv'
  exact ((deficit_limit hm hα hs hv).eventually_lt_const hv').mono (fun _ hj => hj.le)

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
