module

public import UniqueCFT.Entropy.TubeDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On every bounded radius interval the disk entropy is Lipschitz.
This turns the almost-everywhere rooted formula into an integral identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Filter Metric Set
open scoped Interval Topology
variable {S : Finset Site → ℝ} {b r x y R : ℝ}

theorem diskCost_zero (h₀ : S ∅ = 0) : diskCost S 0 = 0 := by
  have he : Window (∅ : Set ℂ) := ⟨MeasurableSet.empty, Bornology.isBounded_empty⟩
  have hx (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
    ext i
    simp only [mem_sites he.bounded, notMem_empty, Finset.notMem_empty]
  simp [diskCost,average,hx,h₀]

theorem diskCost_dist_le (hb : SiteBound S b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    dist (diskCost S x) (diskCost S y) ≤ 2 * Real.pi * R * b * dist x y := by
  have h := diskCost_increment_bound hb hx (sub_nonneg.mpr hxy)
  rw [add_sub_cancel] at h
  have hb' := (abs_nonneg _).trans (hb 0 ∅)
  rw [dist_comm, dist_comm x y, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
  apply h.trans
  rw [mul_comm (y-x)]
  have hp := mul_le_mul_of_nonneg_left (show 2*x + (y-x) ≤ 2*R by linarith) Real.pi_pos.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hp]) hb') (sub_nonneg.mpr hxy)

theorem diskCost_lipschitzOn (hb : SiteBound S b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    LipschitzOnWith (2 * Real.pi * y * b).toNNReal (diskCost S) (Icc x y) := by
  have hp : 0 ≤ 2 * Real.pi * y * b := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hx.trans hxy))
    ((abs_nonneg _).trans (hb 0 ∅))
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.coe_toNNReal _ hp]
  rcases le_total u v with huv | hvu
  · exact diskCost_dist_le hb (hx.trans hu.1) huv hv.2
  · rw [dist_comm,dist_comm u]
    exact diskCost_dist_le hb (hx.trans hv.1) hvu hu.2

theorem diskCost_ac (hb : SiteBound S b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (diskCost S) x y := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := (2 * Real.pi * y * b).toNNReal)
  rw [uIcc_of_le hxy]
  exact diskCost_lipschitzOn hb hx hxy

theorem diskCost_integral_sub (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ r in x..y, 2 * Real.pi * r * rootMean S r) = diskCost S y - diskCost S x := by
  rw [← (diskCost_ac hb hx hxy).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_continuousAt_rootMean h hb] with r hc hr
  rw [uIoc_of_le hxy] at hr
  exact (diskCost_hasDerivAt h hs hb (hx.trans_lt hr.1) hc).deriv.symm

theorem diskCost_integral (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (h₀ : S ∅ = 0) (hr : 0 ≤ r) :
    diskCost S r = ∫ t in (0 : ℝ)..r, 2 * Real.pi * t * rootMean S t := by
  rw [diskCost_integral_sub h hs hb le_rfl hr, diskCost_zero h₀, sub_zero]

end UniqueCFT.Entropy.Sweep
end
