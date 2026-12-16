module

public import UniqueCFT.Analysis.Modular.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-! Strong convergence of the low-frequency cutoffs. The common dense
range of C(1-C) removes both spectral endpoints before approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology Real

theorem threshold_tendsto : Tendsto threshold atTop (𝓝 0) := by
  have hl : Tendsto level atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)
  have hd : Tendsto decay atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop Real.pi_pos)
  apply squeeze_zero (fun n => (threshold_pos n).le) threshold_le_sq
  simpa only [zero_pow (by decide : 2 ≠ 0)] using hd.pow 2

private theorem middle_error (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - middle n s) * (s * (1 - s))‖ ≤ 2 * threshold n := by
  have hp := sub_nonneg.mpr hs.2
  have hm := middle_mem n s
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hm.2) (mul_nonneg hs.1 hp))]
  rcases le_total (2 * threshold n) s with h | h
  · rcases le_total (2 * threshold n) (1 - s) with h' | h'
    · rw [middle, edge_zero h, edge_zero h', zero_add, sub_zero, sub_self, zero_mul]
      exact mul_nonneg (by norm_num) (threshold_pos _).le
    · exact (mul_le_of_le_one_left (mul_nonneg hs.1 hp)
        (sub_le_self _ hm.1)).trans ((mul_le_of_le_one_left hp hs.2).trans h')
  · exact (mul_le_of_le_one_left (mul_nonneg hs.1 hp)
      (sub_le_self _ hm.1)).trans ((mul_le_of_le_one_right hs.1 (sub_le_self _ hs.1)).trans h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

private theorem smooth_bound (n : ℕ) :
    ‖(1 - low S n) * (transform S * (1 - transform S))‖ ≤ 2 * threshold n := by
  have h := transform_selfAdjoint S
  have he : transform S * (1 - transform S) =
      cfc (fun s : ℝ => s * (1 - s)) (transform S) := by
    conv_lhs => rw [← cfc_id ℝ _ h, ← cfc_one ℝ _ h]
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop),
      ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [he, low, ← cfc_one ℝ _ h, ← cfc_sub _ _ _ (by fun_prop) (middle_continuous n).continuousOn,
    ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  exact norm_cfc_le (mul_nonneg (by norm_num) (threshold_pos _).le)
    fun _ hs => middle_error n (spectrum_transform S hs)

/-- All vectors are strong limits of their modular cutoffs. -/
theorem low_tendsto (x : E) : Tendsto (fun n => low S n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := (smoothing_dense S).exists_dist_lt x (half_pos hε)
  let z := (transform S * (1 - transform S)) y
  have hx : ‖x - z‖ < ε / 2 := by rwa [dist_eq_norm] at hy
  have ht : Tendsto (fun n => 2 * threshold n * ‖y‖) atTop (𝓝 0) := by
    simpa using (threshold_tendsto.const_mul 2).mul_const ‖y‖
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hz : ‖z - low S n z‖ ≤ 2 * threshold n * ‖y‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (smooth_bound S n) y
  rw [dist_comm, dist_eq_norm, show x - low S n x =
    (x - z - low S n (x - z)) + (z - low S n z) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by
    linarith [high_bound S n (x - z), show 2 * threshold n * ‖y‖ < ε / 2 from hn])

end UniqueCFT.Modular
end
