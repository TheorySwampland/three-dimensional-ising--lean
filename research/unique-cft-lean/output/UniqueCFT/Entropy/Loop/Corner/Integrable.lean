module

public import UniqueCFT.Entropy.Loop.Corner.Half
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable majorant on a whole corner ray, with an arbitrary
positive linear clearance for the half-disk test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open MeasureTheory Set TwoSided Real Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M β K s : ℝ}

theorem integrable_ray_bound (hK : 0 ≤ K) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => K * (1+log (2+x*s)) / (1+x*s)^2) (Ioi 0) := by
  let F := fun x : ℝ => -((2+log (2+x*s))/(2+x*s))
  let f := fun x : ℝ => s * (1+log (2+x*s)) / (2+x*s)^2
  have hd (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : HasDerivAt F (f x) x := by
    have hp : 0 ≤ x := hx
    have hn : 2+x*s ≠ 0 := by positivity
    have hu := ((hasDerivAt_id' x).mul_const s).const_add 2
    refine ((((hu.log hn).const_add 2).div hu hn).neg).congr_deriv ?_
    unfold f
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => 2+x*s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hs)
    have ha := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hu
    have hb := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu
    simpa only [F,Function.comp_def,id_eq,← add_div,zero_add,neg_zero] using (ha.add hb).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (by
    intro x hx
    have hn := log_nonneg (by linarith only [mul_pos (show 0 < x from hx) hs] : 1 ≤ 2+x*s)
    unfold f
    positivity) ht
  have hm : Measurable (fun x : ℝ => K * (1+log (2+x*s)) / (1+x*s)^2) := by fun_prop
  refine Integrable.mono' (hi.const_mul (4*K/s)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := mul_pos (show 0 < x from hx) hs
  have hn := log_nonneg (by linarith only [hp] : 1 ≤ 2+x*s)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold f
  have he : 4*K/s * (s * (1+log (2+x*s)) / (2+x*s)^2) =
      4 * (K * (1+log (2+x*s))) / (2+x*s)^2 := by field_simp
  rw [he,div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4, mul_assoc _ 4]
  have hb : (2+x*s)^2 ≤ 4 * (1+x*s)^2 := by linarith only [hp,sq_nonneg (x*s)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem integrable_O (hs : Submodular S) (hm : SiteBound S M) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hβ : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (O S β) (Ioi 0) := by
  have hi := integrable_ray_bound hK (show 0 < (1:ℝ) from one_pos)
  simp only [mul_one] at hi
  refine Integrable.mono' hi (measurable_O S β).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact (O_half hs hm hβ (le_refl x)).trans (hh x hx)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
