module

public import NonzeroQFT.TwoPointTubeStrip
public import NonzeroQFT.SpectralTubeIntegral
public import NonzeroQFT.RegularityHolomorphicLimit

/-! A two-point angular chart from cone-supported approximating spectral measures. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory NonzeroQFT Filter Set
open scoped Topology

/-- Subtract a positive delay from the time coordinate of the chart. -/
def twoPointTubeDelay (d : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => z k - if k = 0 then (d : ℂ) else 0

@[simp] theorem coordinateTubeMargin_twoPointTubeDelay (d : ℝ) (z : Fin 3 → ℂ) :
    coordinateTubeMargin 0 (twoPointTubeDelay d z) = coordinateTubeMargin 0 z - d := by
  have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin 3), |(twoPointTubeDelay d z i).im|) =
      ∑ i ∈ Finset.univ.erase (0 : Fin 3), |(z i).im| := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [twoPointTubeDelay, (Finset.mem_erase.mp hi).1]
  unfold coordinateTubeMargin
  rw [hsum]
  simp only [twoPointTubeDelay, eq_self, ite_true, Complex.sub_re, Complex.ofReal_re]
  ring

theorem differentiable_twoPointTubeDelay (d : ℝ) : Differentiable ℂ (twoPointTubeDelay d) := by
  apply differentiable_pi.mpr
  intro k
  exact (differentiable_apply k).sub_const _

/-- The mass bound from the reflected pair, its soft support assertion, and
convergence of the real traces give a holomorphic angular chart. The factor
`exp (3 |Im z|)` comes from the cubic inverse power of the maximal admissible delay. -/
theorem twoPointAngularStrip_of_spectral_approximations
    {profile : ℝ → ℂ} {t r C γ : ℝ} {Z : ℂ → Fin 3 → ℂ}
    (hγ : 0 < γ) (hC : 0 ≤ C) (hZ : Differentiable ℂ Z)
    (hmargin : ∀ z ∈ angularVerticalStrip t r,
      γ * Real.exp (-|z.im|) ≤ coordinateTubeMargin 0 (Z z))
    (happrox : ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ μ : ℕ → FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)),
        (∀ n, (μ n).toMeasure.support ⊆ coordinateSpectralCone) ∧
        (∀ n, (μ n).toMeasure.real univ ≤ C / d ^ 3) ∧
        (∀ s : ℝ, |s-t| < r → d < coordinateTubeMargin 0 (Z s) →
          Tendsto (fun n => spectralTubeTransform (μ n).toMeasure (twoPointTubeDelay d (Z s)))
            atTop (𝓝 (profile s)))) :
    ∃ B ≥ 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s-t| < r → F s = profile s) ∧
      ∀ z ∈ angularVerticalStrip t r,
        ‖F z‖ ≤ B * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  let L := min 1 (γ / 2)
  have hL : 0 < L := lt_min (by norm_num) (half_pos hγ)
  have hLC : 0 ≤ C / L ^ 3 := by positivity
  refine ⟨(C / L ^ 3) * Real.exp 3, mul_nonneg hLC (Real.exp_nonneg _),
    twoPointAngularStrip_of_rectangles hLC ?_⟩
  intro b hb
  let d := L * Real.exp (-b)
  have hd : 0 < d := mul_pos hL (Real.exp_pos _)
  have hd1 : d ≤ 1 :=
    (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le))).trans
      (min_le_left _ _)
  obtain ⟨μ, hμ, hmass, htrace⟩ := happrox d hd hd1
  let U := twoPointAngularRectangle t r b
  have hdm : ∀ z ∈ U, d < coordinateTubeMargin 0 (Z z) := by
    intro z hz
    have hb' : |z.im| < b := hz.2
    calc
      d ≤ (γ / 2) * Real.exp (-b) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
      _ < γ * Real.exp (-b) := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ ≤ γ * Real.exp (-|z.im|) :=
        mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith)) hγ.le
      _ ≤ _ := hmargin z hz.1
  have hT : MapsTo (fun z => twoPointTubeDelay d (Z z)) U
      {w | 0 < coordinateTubeMargin 0 w} := by
    intro z hz
    change 0 < coordinateTubeMargin 0 (twoPointTubeDelay d (Z z))
    rw [coordinateTubeMargin_twoPointTubeDelay]
    exact sub_pos.mpr (hdm z hz)
  let G (n : ℕ) (z : ℂ) := spectralTubeTransform (μ n).toMeasure (twoPointTubeDelay d (Z z))
  have hG : ∀ n, DifferentiableOn ℂ (G n) U := fun n =>
    (differentiableOn_spectralTubeTransform (μ n).toMeasure (hμ n)).comp
      ((differentiable_twoPointTubeDelay d).comp hZ).differentiableOn hT
  have hD : C / d ^ 3 = (C / L ^ 3) * Real.exp (3 * b) := by
    have hex : Real.exp (3 * b) = Real.exp b ^ 3 := by
      rw [show 3 * b = b + b + b by ring, Real.exp_add, Real.exp_add]
      ring
    rw [show d = L * Real.exp (-b) by rfl, Real.exp_neg, mul_pow, inv_pow, div_mul_eq_div_div,
      div_inv_eq_mul, hex]
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖G n z‖ ≤ (C / L ^ 3) * Real.exp (3 * b) := by
    rw [← hD]
    exact (norm_spectralTubeTransform_le (μ n).toMeasure (hμ n) (hT hz).le).trans (hmass n)
  obtain ⟨F, hF, hB, hlim⟩ := exists_holomorphic_limit_of_norm_le
    (isOpen_twoPointAngularRectangle t r b) (l := (atTop : Filter ℕ))
    (mul_nonneg hLC (Real.exp_nonneg _)) hG hbound
  refine ⟨F, hF, fun s hs => ?_, hB⟩
  have hU : (s : ℂ) ∈ U := by
    show |((s : ℂ)).re - t| < r ∧ |((s : ℂ)).im| < b
    simp [hs, hb]
  exact hlim s hU (htrace s hs (hdm s hU))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
