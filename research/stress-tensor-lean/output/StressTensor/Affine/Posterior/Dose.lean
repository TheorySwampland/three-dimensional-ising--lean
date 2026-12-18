module

public import StressTensor.Affine.Posterior.Basic
import Mathlib.Tactic.Linarith

/-! Two thresholds avoid a dependence of the truncation radius on itself.
First shrink the neighbourhood used to control the exterior model. Only
then choose the test dose for the full support of the additional readout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter UniqueCFT.Overlap

/-- Compare doses at an arbitrary smaller scale, including the case of
equal scales. -/
private theorem compare (ν : CriticalState) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ r k : ℝ, 1 ≤ r → r ≤ k →
      c / varianceScale ν k ≤ d / varianceScale ν r := by
  obtain ⟨γ, A, _, hγ, hA, h⟩ := varianceScale_ratio ν
  refine ⟨d / A, div_pos hd hA, ?_⟩
  intro r k hr hk
  have hr' := zero_lt_one.trans_le hr
  have hk' := hr'.trans_le hk
  have hrk : varianceScale ν r ≤ A * varianceScale ν k := by
    apply (h r k hr hk).trans
    apply mul_le_mul_of_nonneg_right _ (varianceScale_pos ν hk').le
    exact mul_le_of_le_one_right hA.le (Real.rpow_le_one
      (div_nonneg hr'.le hk'.le) ((div_le_one hk').mpr hk) (by linarith))
  apply (div_le_div_iff₀ (varianceScale_pos ν hk') (varianceScale_pos ν hr')).mpr
  exact (mul_le_mul_of_nonneg_left hrk (div_pos hd hA).le).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ _ hA.ne'])

/-- The added observation uses an arbitrary test scale k. Its support
diameter is at most 2L k. The exterior uses scale s and may be unbounded
in diameter. -/
theorem choose_dose (ν : CriticalState) {d L ε : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, 1 ≤ k → k ≤ s →
      ∃ r M t u : ℝ, 1 ≤ r ∧ 2 * L * k ≤ M * r ∧ DoseThreshold ν 2 ε t ∧
        DoseThreshold ν M ε u ∧ d / varianceScale ν s ≤ (t / 2) / varianceScale ν r ∧
        c / varianceScale ν k ≤ (t / 2) / varianceScale ν r ∧
        c / varianceScale ν k ≤ u / varianceScale ν r := by
  obtain ⟨t, ht, hth⟩ := exists_dose_threshold ν (by norm_num : (0:ℝ) < 2) hε
  obtain ⟨θ, hθ, hloc⟩ := small_relative_weight ν hd (half_pos ht)
  let α := min θ 1
  have hα : 0 < α := lt_min hθ one_pos
  let M := 2 * L / α
  have hM : 0 < M := div_pos (by positivity) hα
  obtain ⟨u, hu, hut⟩ := exists_dose_threshold ν hM hε
  obtain ⟨c, hc, hcomp⟩ := compare ν (lt_min (half_pos ht) hu)
  refine ⟨c, hc, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / θ))] with s hs
  intro k hk hks
  let r := min k (θ * (s:ℝ))
  have hr : 1 ≤ r := le_min hk (by simpa only [mul_comm θ] using (div_le_iff₀ hθ).mp hs)
  have ha : α * k ≤ r := le_min
    (mul_le_of_le_one_left (zero_le_one.trans hk) (min_le_right _ _))
    (mul_le_mul (min_le_left _ _) hks (zero_le_one.trans hk) hθ.le)
  have hv := (varianceScale_pos ν (zero_lt_one.trans_le hr)).le
  have hb := hcomp r k hr (min_le_left _ _)
  refine ⟨r, M, t, u, hr, ?_, hth, hut, hloc r s hr (min_le_right _ _),
    hb.trans (div_le_div_of_nonneg_right (min_le_left _ _) hv),
    hb.trans (div_le_div_of_nonneg_right (min_le_right _ _) hv)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left ha hM.le)
  rw [← mul_assoc, show M * α = 2 * L from div_mul_cancel₀ _ hα.ne']

end StressTensor.Affine.Posterior
end
