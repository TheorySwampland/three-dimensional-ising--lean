module

public import UniqueCFT.Entropy.Roll.Focus
public import UniqueCFT.Entropy.Roll.Scale
public import UniqueCFT.Entropy.Roll.Secant

/-! Cost of a thin remote annulus on a single log-radius interval.
The two short straight arms are measured on a slightly wider interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s r t η δ y c v l ε : ℝ} {w : ℝ → ℝ}

theorem annulus (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hv : 0 < v) (hl : v ≤ δ) (he : r^2 - s^2 ≤ δ*v*s^2/2)
    (hs : StripEntropy S M) (hm : Mask (angleMask w) ε) (he' : ε ≤ δ/4)
    (hc : 0 < c) (ht : 0 ≤ t+η/2) (hu : 8*(r^2-r*s*(t+η/2)) ≤ c^2*s^2)
    (hl₀ : s ≤ l) (hl₁ : l ≤ r) (hy : (1+y)*l ≤ r) (h₀ : 0 ≤ y) :
    2*δ^3 * (∫ ρ in Ico s l, ρ * remoteLoss S y c ρ) ≤
      16*π * bill S w v s r + δ^2 * middle S s r t η := by
  have hx := (focus_lower h hδ hd hs hc hl₀ hl₁ hy h₀).trans
    (band h hδ hd hs (shadow_probe s r c) (fun _ _ => sdiff_subset)
      (fun _ hz => shadow_disjoint h hc ht hu hz))
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg δ),
    payment_le h hδ hd hv hl he hs hm he' true, payment_le h hδ hd hv hl he hs hm he' false]

/-- Physical remote-root observation in logarithmic variables. -/
def signal (S : Finset Site → ℝ) (y c u : ℝ) :=
  exp u ^ 2 * remoteLoss S y c (exp u)

def masked (S : Finset Site → ℝ) (w : ℝ → ℝ) (v u : ℝ) :=
  angleMean S (exp u) w v

theorem signal_nonneg (hs : Submodular S) (hc : 0 < c) (y u : ℝ) :
    0 ≤ signal S y c u :=
  mul_nonneg (sq_nonneg _) (remote_nonneg hs hc (exp_pos u) _)

theorem measurable_signal (S : Finset Site → ℝ) (y c : ℝ) :
    Measurable (signal S y c) :=
  (measurable_exp.pow_const _).mul ((remote_measurable _ _ _).comp measurable_exp)

theorem signal_integrable (hm : SiteBound S M) (y c T A B : ℝ) :
    IntervalIntegrable (fun u => signal S y c (T+u)) volume A B := by
  have hi (a b : ℝ) : IntegrableOn (fun u => signal S y c (T+u)) (Ioc a b) := by
    have hf : Measurable (fun u : ℝ => signal S y c (T+u)) :=
      (measurable_signal _ _ _).comp (measurable_const.add measurable_id')
    apply Integrable.of_bound hf.aestronglyMeasurable ((exp (T+b))^2 * (2*M))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, signal, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (add_le_add_right hu.2 T)) _) (loss_bound hm _ _) (abs_nonneg _) (sq_nonneg _)
  exact ⟨hi A B, hi B A⟩

theorem masked_integrable (h : StripEntropy S M) (hm : Mask (angleMask w) ε)
    (v T A B : ℝ) :
    IntervalIntegrable (fun u => masked S w v (T+u)) volume A B := by
  have hi (a b : ℝ) : IntegrableOn (fun u => masked S w v (T+u)) (Ioc a b) := by
    have hf : Measurable (fun u : ℝ => masked S w v (T+u)) :=
      (angle_measurable h hm _).comp (measurable_exp.comp (measurable_const.add measurable_id'))
    apply Integrable.of_bound hf.aestronglyMeasurable (π * ((exp (T+b))^2 * (2*M)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    exact (angleMean_abs_le h.site hm _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
        (exp_le_exp.mpr (add_le_add_right hu.2 T)) _)
        (mul_nonneg two_pos.le ((abs_nonneg _).trans (h.site 0 ∅)))) pi_pos.le)
  exact ⟨hi A B,hi B A⟩

theorem signal_log (S : Finset Site → ℝ) (y c T : ℝ) {A B : ℝ} (ha : A ≤ B) :
    (∫ ρ in Ico (exp (T+A)) (exp (T+B)), ρ * remoteLoss S y c ρ) =
      ∫ u in A..B, signal S y c (T+u) := by
  have hi := add_le_add_right ha T
  have hd : ∀ u ∈ Ioo (min (T+A) (T+B)) (max (T+A) (T+B)), HasDerivAt exp (exp u) u :=
    fun _ _ => hasDerivAt_exp _
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun ρ => ρ * remoteLoss S y c ρ) continuous_exp.continuousOn hd
    (fun u _ => (exp_pos u).le)
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (exp_le_exp.mpr hi),
    ← he, intervalIntegral.integral_comp_add_left (signal S y c) T]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [signal,Function.comp_apply]
  ring

/-- A fixed guard pair and an angular width can be chosen at any
strictly positive remote distance. -/
theorem choose_guard (hc : 0 < c) :
    ∃ t η δ : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ 0 < η ∧ -1 < t-η ∧ t+η < 1 ∧
      0 < δ ∧ 16*δ ≤ 1-η-|t| ∧ 8*(1-(t+η/2)) < c^2 := by
  let η := min (c^2/32) (1/8)
  have hp : 0 < η := lt_min (by positivity) (by norm_num)
  have hu : η ≤ 1/8 := min_le_right _ _
  have hv : η ≤ c^2/32 := min_le_left _ _
  have ht : 0 < 1-2*η := by linarith
  refine ⟨1-2*η,η,η/16,⟨ht,by linarith⟩,hp,by linarith,by linarith,by positivity,?_,?_⟩
  · rw [abs_of_pos ht]
    linarith
  linarith [sq_pos_of_pos hc]

theorem small_steps (hδ : 0 < δ) (hv : 0 < v) (hc : 8*(1-(t+η/2)) < c^2) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), exp (2*x)^2 - 1 ≤ δ*v/2 ∧
      8*(exp (2*x)^2-exp (2*x)*(t+η/2)) ≤ c^2 := by
  have hm : Tendsto (fun x : ℝ => exp (2*x)) (𝓝[>] 0) (𝓝 1) := by
    have he : Continuous (fun x : ℝ => exp (2*x)) := by fun_prop
    simpa only [mul_zero, exp_zero] using (he.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hi := (hm.pow 2).sub_const 1
  have hj := ((hm.pow 2).sub (hm.mul_const (t+η/2))).const_mul 8
  simp only [one_pow, sub_self, one_mul] at hi hj
  filter_upwards [hi.eventually_lt_const (show 0 < δ*v/2 by positivity),
    hj.eventually_lt_const hc] with x hx hy
  exact ⟨hx.le,hy.le⟩

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
