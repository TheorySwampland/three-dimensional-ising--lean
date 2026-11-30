module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Normed

/-! Locally uniform holomorphic limits of ordered tube cutoff products. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Filter Metric Set

/-- A sequence with summably bounded successive differences on every compact subset of an
open set converges locally uniformly. The bounds may start at a compact-dependent index. -/
theorem exists_locally_uniform_limit_of_summable_differences
    {E H : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [NormedAddCommGroup H] [CompleteSpace H] {U : Set E} (hU : IsOpen U) {F : ℕ → E → H}
    (hbound : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ K, ‖F (n + 1) z - F n z‖ ≤ u n) :
    ∃ G : E → H, TendstoLocallyUniformlyOn F G atTop U := by
  let G (z : E) := F 0 z + ∑' n, (F (n + 1) z - F n z)
  refine ⟨G, (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 ?_⟩
  intro K hKU hK
  obtain ⟨u, hu, hboundK⟩ := hbound K hKU hK
  have hlim := tendstoUniformlyOn_tsum_nat_eventually hu hboundK
  refine tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [tendstoUniformlyOn_iff.1 hlim ε hε] with n hn z hz
  have hsum : ∑ i ∈ Finset.range n, (F (i + 1) z - F i z) = F n z - F 0 z :=
    Finset.sum_range_sub (fun i => F i z) n
  have hdist : dist (G z) (F n z) =
      dist (∑' i, (F (i + 1) z - F i z)) (F n z - F 0 z) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [G]
    abel
  rw [hdist, ← hsum]
  exact hn z hz

/-- Holomorphic functions with summably bounded successive differences on compact subsets
have a locally uniform holomorphic limit. -/
theorem exists_holomorphic_limit_of_summable_differences
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [LocallyCompactSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {U : Set E} (hU : IsOpen U) {F : ℕ → E → H} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hbound : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ K, ‖F (n + 1) z - F n z‖ ≤ u n) :
    ∃ G : E → H, DifferentiableOn ℂ G U ∧ TendstoLocallyUniformlyOn F G atTop U := by
  obtain ⟨G, hG⟩ := exists_locally_uniform_limit_of_summable_differences hU hbound
  have hderiv : ∃ D : E → E →L[ℂ] H,
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (F n)) D atTop U := by
    apply exists_locally_uniform_limit_of_summable_differences hU
    intro K hKU hK
    obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨s, hs, hsK⟩ := hK.exists_isCompact_cthickening
    let δ := min r s
    have hδ : 0 < δ := lt_min hr hs
    have hδU : cthickening δ K ⊆ U := (cthickening_mono (min_le_left r s) K).trans hrK
    have hδK : IsCompact (cthickening δ K) :=
      hsK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right r s) K)
    obtain ⟨u, hu, hboundδ⟩ := hbound _ hδU hδK
    refine ⟨fun n => (2 * u n) / δ, (hu.mul_left 2).div_const δ, ?_⟩
    filter_upwards [hboundδ] with n hn z hz
    let Δ := fun w => F (n + 1) w - F n w
    have hΔ : DifferentiableOn ℂ Δ U := (hF (n + 1)).sub (hF n)
    have hball : ball z δ ⊆ cthickening δ K :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening hz δ)
    have hzδ := hball (mem_ball_self hδ)
    have hmaps : MapsTo Δ (ball z δ) (closedBall (Δ z) (2 * u n)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hn w (hball hw)) (hn z hzδ))
    have hestimate := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (hΔ.mono (hball.trans hδU)) hmaps hδ
    have hzn := hU.mem_nhds (hKU hz)
    simpa only [Δ, fderiv_fun_sub ((hF (n + 1)).differentiableAt hzn)
      ((hF n).differentiableAt hzn)] using hestimate
  obtain ⟨D, hD⟩ := hderiv
  refine ⟨G, fun z hz => ?_, hG⟩
  exact (hasFDerivAt_of_tendsto_locally_uniformly_on' hU hD hF
    (fun _ => hG.tendsto_at) hz).differentiableAt.differentiableWithinAt

/-- An exponential prefactor is summable against a double exponential decay along dyadic
cutoffs. Here `4 ^ n` comes from squaring the cutoff `2 ^ n`. -/
theorem summable_dyadic_double_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C D : ℝ) :
    Summable (fun n : ℕ => C * D ^ n * Real.exp (-(b * Real.exp (a * (4 : ℝ) ^ n)))) := by
  have hgeom : Summable (fun n : ℕ => |C| * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  apply hgeom.of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).eventually_ge_atTop
    ((|D| + 1) / (b * a))] with n hn
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hlarge : (|D| + 1) * n ≤ b * Real.exp (a * (4 : ℝ) ^ n) := by
    calc
      _ ≤ (b * a * (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
        have hc := (div_le_iff₀ (mul_pos hb ha)).mp hn
        have hc' : |D| + 1 ≤ b * a * (2 : ℝ) ^ n := by simpa [mul_comm] using hc
        exact mul_le_mul hc' hn' (by positivity) (by positivity)
      _ = b * (a * (4 : ℝ) ^ n) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a * (4 : ℝ) ^ n)]) hb.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  have hD : |D| ≤ Real.exp |D| := by linarith [Real.add_one_le_exp |D|]
  calc
    _ ≤ |C| * (Real.exp |D| ^ n * Real.exp (-(b * Real.exp (a * (4 : ℝ) ^ n)))) := by
      rw [← mul_assoc]
      gcongr
    _ = |C| * Real.exp ((n : ℝ) * |D| - b * Real.exp (a * (4 : ℝ) ^ n)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)

/-- The compact-dependent propagation exponent preserves locally uniform holomorphic
convergence of a dyadic cutoff sequence. -/
theorem exists_holomorphic_limit_of_dyadic_double_exp
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [LocallyCompactSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {U : Set E} (hU : IsOpen U) {F : ℕ → E → H} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    {a c C D : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbound : ∀ K ⊆ U, IsCompact K → ∃ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖F (n + 1) z - F n z‖ ≤ C * D ^ n * Real.exp (-(θ * c * Real.exp (a * (4 : ℝ) ^ n)))) :
    ∃ G : E → H, DifferentiableOn ℂ G U ∧ TendstoLocallyUniformlyOn F G atTop U := by
  apply exists_holomorphic_limit_of_summable_differences hU hF
  intro K hKU hK
  obtain ⟨θ, hθ, hboundK⟩ := hbound K hKU hK
  exact ⟨_, summable_dyadic_double_exp ha (mul_pos hθ hc) C D, hboundK⟩

end NonzeroQFT
end
