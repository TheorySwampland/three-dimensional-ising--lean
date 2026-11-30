module

public import NonzeroQFT.RegularityPhysicalChart
public import NonzeroQFT.RegularitySine
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The transverse strip trace on the inner circle of the three-circle propagation. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set Metric
open scoped Topology

/-- On the inner circle the continued longitudinal sections agree with the
joint chart at the reached point. Each Haar trace thus extends across the
same transverse strip with the original chart's bound. -/
theorem exists_inner_transverse_strip {n : ℕ} {f : Config 2 n → ℝ}
    (y v d : Config 2 n) {c r ρ B : ℝ} (hc : 0 < c) (hr : 0 < r) (hr₁ : r < 1)
    (hroom : 2 * r * ‖v‖ + c * Real.exp 1 * ‖d‖ < ρ)
    {H : UnitAddCircle → ℂ → ℂ} (hH : ∀ a, DifferentiableOn ℂ (H a) (ball 0 5))
    (htrace : ∀ a, ∀ᶠ s : ℝ in 𝓝 0,
      H a s = (f (y + (c * periodOneSine a) • d + (1-s) • v) : ℂ))
    {G : (Fin n → Fin 3 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 ρ))
    (hbound : ∀ w ∈ ball 0 ρ, ‖G w‖ ≤ B)
    (hreal : ∀ u ∈ ball (0 : Config 2 n) ρ, G (complexifyConfig u) = (f ((y+v)+u) : ℂ)) :
    ∀ ζ : ℂ, ‖ζ‖ = r → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {w | |w.im| < 1 / (2 * Real.pi)} ∧
      (∀ w : ℂ, |w.im| < 1 / (2 * Real.pi) → ‖F w‖ ≤ B) ∧
      ∀ t : ℝ, F t = H (t : UnitAddCircle) ζ := by
  let γ : ℝ := 1 / (2 * Real.pi)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let s (w : ℂ) := (c : ℂ) * Complex.sin (((2 * Real.pi : ℝ) : ℂ) * w)
  let a (z w : ℂ) := (-z) • complexifyConfig v + s w • complexifyConfig d
  have hsr (t : ℝ) : s (t : ℂ) = ((c * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
    simp only [s, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_ofNat]
  have hm (z w : ℂ) (hz : ‖z‖ ≤ 2*r) (hw : |w.im| < γ) : a z w ∈ ball 0 ρ := by
    have ht : (2 * Real.pi) * |w.im| < 1 := by
      simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hw
    have him : |(((2 * Real.pi : ℝ) : ℂ) * w).im| ≤ 1 := by
      simpa only [Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using ht.le
    have hs : ‖s w‖ ≤ c * Real.exp 1 := by
      simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left ((norm_sin_le_exp_im _).trans (Real.exp_le_exp.mpr him)) hc.le
    apply mem_ball_zero_iff.mpr
    apply (norm_add_le _ _).trans_lt
    simp only [norm_smul, norm_neg, norm_complexifyConfig]
    exact (add_le_add (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))).trans_lt hroom
  have hζ (w : ℂ) : Differentiable ℂ (fun z => a z w) := by dsimp [a]; fun_prop
  have hw (z : ℂ) : Differentiable ℂ (a z) := by dsimp [a, s]; fun_prop
  have hrealstrip (t : ℝ) : |(t : ℂ).im| < γ := by simpa using hγ
  intro ζ hζr
  have hζr' : ‖ζ‖ < 2*r := by linarith
  refine ⟨G ∘ a ζ, hG.differentiableOn.comp (hw ζ).differentiableOn
    (fun w h => hm ζ w hζr'.le h), fun w h => hbound _ (hm ζ w hζr'.le h), ?_⟩
  intro t
  let P (z : ℂ) := G (a z t)
  have hPa : AnalyticOnNhd ℂ P (ball 0 (2*r)) := by
    intro z hz
    exact AnalyticAt.comp (f := fun z => a z (t : ℂ))
      (hG _ (hm z t (mem_ball_zero_iff.mp hz).le (hrealstrip t))) ((hζ (t : ℂ)).analyticAt z)
  have hHa : AnalyticOnNhd ℂ (H (t : UnitAddCircle)) (ball 0 (2*r)) :=
    ((hH _).analyticOnNhd isOpen_ball).mono (ball_subset_ball (by linarith))
  have hreal_eq : ∀ᶠ u : ℝ in 𝓝 0, P (u : ℂ) = H (t : UnitAddCircle) (u : ℂ) := by
    filter_upwards [htrace (t : UnitAddCircle), ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2*r)] with u hu hur
    let b : Config 2 n := (-u) • v + (c * Real.sin (2 * Real.pi * t)) • d
    have he : complexifyConfig b = a u t := by
      simp only [b, a, complexifyConfig_add, complexifyConfig_smul, Complex.ofReal_neg, hsr]
    have hb : b ∈ ball 0 ρ := by
      apply mem_ball_zero_iff.mpr
      rw [← norm_complexifyConfig b, he]
      apply mem_ball_zero_iff.mp (hm (u : ℂ) t ?_ (hrealstrip t))
      simpa only [Complex.norm_real] using (mem_ball_zero_iff.mp hur).le
    rw [hu, periodOneSine_coe]
    change G (a u t) = _
    rw [← he, hreal b hb]
    congr 2
    dsimp [b]
    rw [sub_smul, one_smul, neg_smul]
    abel
  have hco : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu => by simpa using hu
  have heq := hPa.eqOn_of_preconnected_of_frequently_eq hHa (convex_ball _ _).isPreconnected
    (mem_ball_self (by positivity : 0 < 2*r))
    (hco.frequently ((hreal_eq.filter_mono nhdsWithin_le_nhds).frequently))
  exact heq (mem_ball_zero_iff.mpr hζr')

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
