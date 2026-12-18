module

public import StressTensor.Local.Schedule
public import StressTensor.Local.Remote.Continuity

/-! A single deconvolved magnetic characteristic function is an
admissible exterior test on every sequence of sensor grids. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Schedule

open Filter MeasureTheory ProbabilityTheory
open UniqueCFT.Observation
open Grid (siteLift Physical)
open Remote (cosine)
open scoped Topology RealInnerProductSpace ENNReal

variable {s : ℕ → ℕ} {L : ℕ} {u : ∀ n, Space s L n} {v : Physical}

theorem sensor_distance (hu : Tendsto (fun n => siteLift (s n) L (u n)) atTop (𝓝 v))
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ‖right s L (a n) (b n) (u (b n)) - left s L (a n) (b n) (u (a n))‖)
      atTop (𝓝 0) := by
  have h := (hu.comp hb).dist (hu.comp ha)
  rw [dist_self] at h
  refine h.congr fun n => ?_
  rw [← dist_eq_norm]
  rfl

theorem cosine_projection {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U : E →ₗᵢ[ℝ] H) (u : E) (y : H) :
    cosine u (readProjection U y) = cosine (U u) y := by
  rw [cosine,cosine,readProjection_inner_right,U.norm_map]

theorem cosine_test (hu : Tendsto (fun n => siteLift (s n) L (u n)) atTop (𝓝 v)) :
    Test s L (fun n => cosine (u n)) := by
  let B := ‖v‖ + 1
  have hb : ∀ᶠ n in atTop, ‖u n‖ ≤ B := by
    simpa only [LinearIsometry.norm_map] using hu.norm.eventually_le_const (show ‖v‖ < B from
      lt_add_one _)
  have hm (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (cosine (u n)) p (pure s L n) := by
    simpa only [add_zero] using Remote.cosine_moments (u n) 0 p hp
  refine ⟨fun _ => Remote.cosine_continuous _, ⟨Real.sqrt (Real.exp (B^2/2)^8),?_⟩, ?_⟩
  · filter_upwards [hb] with n hn
    have h₈ : MemLp (cosine (u n)) ((8:ℕ) : ℝ≥0∞) (pure s L n) := hm n _ (by simp)
    have hi := h₈.integrable_norm_pow (by decide)
    simp only [Real.norm_eq_abs, (show Even (8:ℕ) by decide).pow_abs] at hi
    have hi' : MemLp (fun y => cosine (u n) y ^ 4) 2 (pure s L n) := by
      apply (memLp_two_iff_integrable_sq (by unfold cosine; fun_prop)).mpr
      simpa only [← pow_mul] using hi
    apply L2Bound.of_integral_le hi' (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    simpa only [← pow_mul] using Remote.cosine_eighth hn
  apply CauchyFourth.of_pair (first_law s L) (last_law s L)
    (Eventually.of_forall fun n => hm n 4 (by simp))
  intro a b ha hb'
  simp only [first,last,cosine_projection]
  apply Remote.tendsto_cosine_fourth (B := B) (sensor_distance hu ha hb')
  · simpa only [LinearIsometry.norm_map] using hb'.eventually hb
  simpa only [LinearIsometry.norm_map] using ha.eventually hb

end StressTensor.Local.Schedule
end
