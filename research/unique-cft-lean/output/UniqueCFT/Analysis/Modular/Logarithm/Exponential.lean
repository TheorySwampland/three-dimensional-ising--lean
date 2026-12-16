module

public import UniqueCFT.Analysis.Modular.Logarithm.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spectral formulas for the analytic orbit on the closed strip.
The graph condition supplies the full exponential moment at the
opposite edge by Fatou's lemma. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Complex MeasureTheory Filter Borchers
open scoped InnerProductSpace Real Topology ENNReal

theorem integrable_of_frequent_bound {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {f : ι → X → ℝ} {g : X → ℝ} {C : ℝ}
    (hi : ∀ i, Integrable (f i) μ) (hm : AEStronglyMeasurable g μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hb : ∃ᶠ i in l, (∫ x, ‖f i x‖ ∂μ) ≤ C) : Integrable g μ := by
  have hs : (∫⁻ x, ‖g x‖ₑ ∂μ) = ∫⁻ x, liminf (fun i => ‖f i x‖ₑ) l ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with x hx
    exact hx.eNorm.liminf_eq.symm
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, hs]
  refine ((lintegral_liminf_le' (u := l) (fun i => (hi i).aemeasurable.eNorm)).trans
    (liminf_le_of_frequently_le' ?_)).trans_lt (ENNReal.ofReal_lt_top (r := C))
  exact hb.mono fun i hh => by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi i)]
    exact ENNReal.ofReal_le_ofReal hh

theorem middle_eventually {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    ∀ᶠ n in atTop, middle n s = 1 := by
  have hu : Tendsto (fun n => 2 * threshold n) atTop (𝓝 0) := by
    simpa using threshold_tendsto.const_mul 2
  filter_upwards [hu.eventually (gt_mem_nhds hs),
    hu.eventually (gt_mem_nhds (sub_pos.mpr ht))] with n h₁ h₂
  rw [middle, edge_zero h₁.le, edge_zero h₂.le, zero_add, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

theorem exponential_moment (h : Graph S x y) :
    Integrable (fun s => Real.exp (-(2*π) * angular s.val)) (spectral S x) := by
  let z := (π : ℂ) * I
  have hz : z.im = π := by simp [z]
  have hs : z ∈ strip := by simpa [z, strip] using Real.pi_pos.le
  let f (n : ℕ) (s : spectrum ℝ (transform S)) := ‖windowPower n z s.val‖ ^ 2
  have hi (n : ℕ) : Integrable (f n) (spectral S x) :=
    spectral_integrable S x ((windowPower_continuous n z).norm.pow 2).continuousOn
  refine integrable_of_frequent_bound (l := atTop) (C := (max ‖x‖ ‖y‖)^2)
    hi (by apply Measurable.aestronglyMeasurable; unfold angular logRatio; fun_prop) ?_ ?_
  · filter_upwards [spectral_interior S x] with s hs'
    apply tendsto_const_nhds.congr'
    filter_upwards [middle_eventually hs'.1 hs'.2] with n hn
    unfold f
    rw [norm_windowPower, hn, hz, mul_one, sq, ← Real.exp_add]
    congr 1
    ring
  · refine .of_forall fun n => ?_
    have he (s : spectrum ℝ (transform S)) : ‖f n s‖ = f n s :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp only [he, f, ← norm_smooth_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) (smooth_le h n hs) _

theorem exponential_integrable (h : Graph S x y) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2 * π) :
    Integrable (fun s => Real.exp (-u * angular s.val)) (spectral S x) := by
  refine ((integrable_const (1 : ℝ)).add (exponential_moment h)).mono_nonneg
    (by apply Measurable.aestronglyMeasurable; unfold angular logRatio; fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le) ?_
  refine ae_of_all _ fun s => ?_
  change Real.exp (-u * angular s.val) ≤ 1 + Real.exp (-(2*π) * angular s.val)
  rcases le_total 0 (angular s.val) with ha | ha
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ha)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hu') ha)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem norm_power_integral (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) :
    ‖power S x z‖ ^ 2 = ∫ s, Real.exp (-(2*z.im) * angular s.val) ∂spectral S x := by
  have ht := ((power_tendsto h hz).norm.pow 2).congr fun n => norm_smooth_integral S x n z
  refine tendsto_nhds_unique ht (tendsto_integral_of_dominated_convergence _
    (fun n => (spectral_integrable S x ((windowPower_continuous n z).norm.pow 2).continuousOn
      ).aestronglyMeasurable) (exponential_integrable h (mul_nonneg zero_le_two hz.1)
      (mul_le_mul_of_nonneg_left hz.2 zero_le_two)) ?_ ?_)
  · intro n
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_windowPower, mul_pow, sq (Real.exp _),
      ← Real.exp_add, show -z.im * angular s.val + -z.im * angular s.val =
        -(2 * z.im) * angular s.val by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ (middle_mem _ _).1 (middle_mem _ _).2)
  · filter_upwards [spectral_interior S x] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [middle_eventually hs.1 hs.2] with n hn
    rw [norm_windowPower, hn, mul_one, sq, ← Real.exp_add]
    congr 1
    ring

theorem inner_power_integral (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) :
    ⟪x,power S x z⟫_ℂ =
      ∫ s, Complex.exp (z * (I * angular s.val)) ∂spectral S x := by
  have ht := ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (power_tendsto h hz)).congr
    fun n => inner_smooth_integral S x n z
  refine tendsto_nhds_unique ht (tendsto_integral_of_dominated_convergence _
    (fun n => ((windowPower_continuous n z).comp continuous_subtypeVal).aestronglyMeasurable)
    (exponential_integrable h hz.1 (hz.2.trans (by linarith [Real.pi_pos]))) ?_ ?_)
  · intro n
    refine ae_of_all _ fun s => ?_
    rw [norm_windowPower]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (middle_mem _ _).2
  · filter_upwards [spectral_interior S x] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [middle_eventually hs.1 hs.2] with n hn
    rw [windowPower_eq, hn, ofReal_one, mul_one]

end UniqueCFT.Modular.Logarithm
end
