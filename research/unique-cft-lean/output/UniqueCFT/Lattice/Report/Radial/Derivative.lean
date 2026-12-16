module

public import UniqueCFT.Lattice.Report.Radial.State
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! Derivatives on all finite tables give the derivative in the
weighted Banach space. A geometric bound on a fixed neighborhood
dominates every coordinate of every sufficiently short secant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Metric
open scoped Classical Topology ENNReal

set_option synthInstance.maxHeartbeats 100000 in
theorem hasDerivAt_of_levels {A : Type} [Fintype A] {u v : ℝ → Space A} {C r : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hC : 0 ≤ C)
    (h : ∀ᶠ z in 𝓝 (0:ℝ), ∀ n y,
      HasDerivAt (fun t => u t n y) (v z n y) z ∧ |v z n y| ≤ C*r^n) :
    HasDerivAt u (v 0) 0 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
  let W (z : ℝ) : Space A :=
    if z ∈ ball (0:ℝ) δ then z⁻¹ • (u z - u 0) else 0
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℝ), W z = z⁻¹ • (u (0+z) - u 0) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) hδ)] with z hz
    simp only [W,ite_eq_left hz,zero_add]
  have hb : Tendsto (fun n : ℕ => C*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
  have hn (n : ℕ) : 0 ≤ C*r^n := mul_nonneg hC (pow_nonneg hr.1.le _)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (LpBox.tendsto (u := W) (v := v 0) hb ?_ ?_ ?_).congr' hh
  · intro z n
    refine (pi_norm_le_iff_of_nonneg (hn n)).mpr fun y => ?_
    by_cases hz : z ∈ ball (0:ℝ) δ
    · simp only [W,ite_eq_left hz]
      change ‖z⁻¹ • (u z n y - u 0 n y)‖ ≤ C*r^n
      by_cases he : z = 0
      · simpa [he] using hn n
      have hm := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => u t n y) (f' := fun t => v t n y)
        (fun t ht => (hd ht n y).1.hasDerivWithinAt)
        (fun t ht => (Real.norm_eq_abs _).trans_le (hd ht n y).2) (mem_ball_self hδ) hz
      rw [sub_zero] at hm
      rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr he),mul_comm ‖z‖]
      exact hm
    · simp only [W,ite_eq_right hz]
      change ‖(0:ℝ)‖ ≤ C*r^n
      exact (norm_zero).trans_le (hn n)
  · intro n
    exact (pi_norm_le_iff_of_nonneg (hn n)).mpr fun y =>
      (Real.norm_eq_abs _).trans_le (h.self_of_nhds n y).2
  intro n
  apply tendsto_pi_nhds.mpr
  intro y
  apply (h.self_of_nhds n y).1.tendsto_slope_zero.congr'
  filter_upwards [hh] with z hz
  rw [hz]
  rfl

end UniqueCFT.Report.Radial
end
