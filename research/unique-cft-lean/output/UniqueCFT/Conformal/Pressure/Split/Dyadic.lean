module

public import UniqueCFT.Conformal.Pressure.Average.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The difference of adjacent dyadic orbit averages is a single
translated increment. A fourth-root bound on the increments gives
a summable modulus at the endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped Topology Interval

variable {H : Type*} [NormedAddCommGroup H]

private theorem fourth_root_half {s : ℝ} (hs : 0 < s) :
    8 * Real.sqrt (Real.sqrt (s/2)) ≤ 7 * Real.sqrt (Real.sqrt s) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
  linarith only [hs]

theorem dyadic_bound {f : ℝ → H} {v : H} (hf : Tendsto f (𝓝[>] 0) (𝓝 v))
    {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hh : ∀ s : ℝ, 0 < s → s ≤ r → ‖f s - f (s/2)‖ ≤ C * Real.sqrt (Real.sqrt s)) :
    ‖f r - v‖ ≤ 8 * C * Real.sqrt (Real.sqrt r) := by
  let u (n : ℕ) := r * (1/2 : ℝ)^n
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  have hle (n : ℕ) : u n ≤ r :=
    mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : Tendsto u atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hp⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).const_mul r
  let t (s : ℝ) := 8 * C * Real.sqrt (Real.sqrt s)
  have he (n : ℕ) : ‖f r - f (u n)‖ ≤ t r - t (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n+1) = u n / 2 by unfold u; rw [pow_succ]; ring]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (f (u n)) _).trans
      have h := mul_le_mul_of_nonneg_left (fourth_root_half (hp n)) hc
      unfold t at *
      linarith only [h,ih,hh _ (hp n) (hle n)]
  apply le_of_tendsto' (tendsto_const_nhds.sub (hf.comp ht)).norm
  intro n
  exact (he n).trans (sub_le_self _ (by unfold t; positivity))

variable [InnerProductSpace ℂ H] [CompleteSpace H] {A : TubeAxis H} {U : Flow (Motion H)}

theorem average_half_vector (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (v : H)
    {s : ℝ} (hs : 0 < s) :
    average U s v - average U (s/2) v =
      (1/2 : ℝ) • (U (s/2) (average U (s/2) v) - average U (s/2) v) := by
  let L := ((U (s/2)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have hc := continuous_orbit h v
  have he : L (∫ t in (0 : ℝ)..(s/2), U t v) = ∫ t in (s/2)..s, U t v := by
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    have ha (t : ℝ) : L (U t v) = U (s/2+t) v := by rw [U.add]; rfl
    simp_rw [ha]
    rw [intervalIntegral.integral_comp_add_left (fun t => U t v), add_zero, add_halves]
  have hm := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (s/2)) (hc.intervalIntegrable (s/2) s)
  rw [← he, ← mul_average (half_pos hs), ← mul_average hs, map_smul] at hm
  have ha : average U s v = (1/2:ℝ) •
      (average U (s/2) v + L (average U (s/2) v)) := by
    apply (smul_right_injective H hs.ne')
    dsimp only
    rw [← hm,smul_smul,smul_add,mul_one_div]
  rw [ha]
  change _ = (1/2:ℝ) • (L (average U (s/2) v) - average U (s/2) v)
  module

theorem average_half (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (v : H) {s : ℝ} (hs : 0 < s) :
    ‖average U s v - average U (s/2) v‖ =
      (1/2 : ℝ) * ‖U (s/2) (average U (s/2) v) - average U (s/2) v‖ := by
  rw [average_half_vector h v hs,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

end UniqueCFT.Entropy.Pressure
end
