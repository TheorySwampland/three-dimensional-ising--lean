module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Recovering the analytic germ of a field from its sine-parametrized trace. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- The inverse at zero of the complex sine agrees on the real axis with the
real arcsine. Only the germ of the inverse is used. -/
private theorem exists_analyticAt_complex_arcsine :
    ∃ q : ℂ → ℂ, q 0 = 0 ∧ AnalyticAt ℂ q 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, q (t : ℂ) = (Real.arcsin t : ℂ) ∧ Real.sin (Real.arcsin t) = t := by
  have hs : AnalyticAt ℂ Complex.sin 0 := Complex.analyticAt_sin
  have hd : deriv Complex.sin 0 ≠ 0 := by simp [Complex.deriv_sin]
  let q := hs.hasStrictDerivAt.localInverse Complex.sin _ 0 hd
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), q (Complex.sin z) = z :=
    HasStrictDerivAt.eventually_left_inverse ..
  have hq : q 0 = 0 := by simpa only [Complex.sin_zero] using hleft.self_of_nhds
  refine ⟨q, hq, ?_, ?_⟩
  · simpa only [Complex.sin_zero] using hs.analyticAt_localInverse hd
  · have hlim : Tendsto (fun t : ℝ => (Real.arcsin t : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.arcsin_zero, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.comp Real.continuous_arcsin).tendsto 0
    filter_upwards [hlim.eventually hleft, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one]
      with t ht hI
    have ht' := Real.sin_arcsin hI.1.le hI.2.le
    exact ⟨by simpa only [← Complex.ofReal_sin, ht'] using ht, ht'⟩

private theorem exists_sine_inverse_germ {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    ∃ (W : (ι → ℂ) → (ι → ℂ)) (w : (ι → ℝ) → (ι → ℝ)),
      W 0 = 0 ∧ AnalyticAt ℂ W 0 ∧ Tendsto w (𝓝 0) (𝓝 0) ∧
      ∀ᶠ x : ι → ℝ in 𝓝 0,
        W (fun i => (x i : ℂ)) = (fun i => (w x i : ℂ)) ∧
        (fun i => c * Real.sin (2 * Real.pi * w x i)) = x := by
  obtain ⟨q, hq₀, hq, hreal⟩ := exists_analyticAt_complex_arcsine
  let W (z : ι → ℂ) (i : ι) := q (z i / (c : ℂ)) / ((2 * Real.pi : ℝ) : ℂ)
  let w (x : ι → ℝ) (i : ι) := Real.arcsin (x i / c) / (2 * Real.pi)
  have hW₀ : W 0 = 0 := by ext; simp [W, hq₀]
  have hw₀ : w 0 = 0 := by ext; simp [w]
  have hW : AnalyticAt ℂ W 0 := by
    apply AnalyticAt.pi
    intro i
    have hproj : AnalyticAt ℂ (fun z : ι → ℂ => z i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt _
    have hdiv : AnalyticAt ℂ (fun z : ι → ℂ => z i / (c : ℂ)) 0 := hproj.div_const
    have hqa : AnalyticAt ℂ q ((0 : ι → ℂ) i / (c : ℂ)) := by simpa using hq
    exact (AnalyticAt.comp (f := fun z : ι → ℂ => z i / (c : ℂ)) hqa hdiv).div_const
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    have hcont : Continuous w := by
      unfold w
      fun_prop
    simpa only [hw₀] using hcont.tendsto 0
  have hparam (i : ι) : Tendsto (fun x : ι → ℝ => x i / c) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_apply i).div_const c).tendsto (0 : ι → ℝ)
  have ht : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨W, w, hW₀, hW, hw, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hparam i).eventually hreal)] with x hcoords
  have hcomplex : W (fun i => (x i : ℂ)) = fun i => (w x i : ℂ) := by
    funext i
    simp only [W, w, Complex.ofReal_div, ← (hcoords i).1]
  have hsin : (fun i => c * Real.sin (2 * Real.pi * w x i)) = x := by
    funext i
    simp only [w, mul_div_cancel₀ _ ht, (hcoords i).2, mul_div_cancel₀ _ hc.ne']
  exact ⟨hcomplex, hsin⟩

/-- The coordinatewise scaled sine has a complex analytic inverse chart near zero
whose image lies in any prescribed product of horizontal strips about the real axis. -/
theorem exists_analytic_sine_inverse_chart {ι : Type*} [Fintype ι]
    {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∃ ρ > 0, ∃ W : (ι → ℂ) → (ι → ℂ), AnalyticOnNhd ℂ W (Metric.ball 0 ρ) ∧
      (∀ z ∈ Metric.ball 0 ρ, ∀ i, |(W z i).im| < σ) ∧
      ∀ x ∈ Metric.ball (0 : ι → ℝ) ρ, ∃ u : ι → ℝ,
        W (fun i => (x i : ℂ)) = (fun i => (u i : ℂ)) ∧
        (fun i => c * Real.sin (2 * Real.pi * u i)) = x := by
  obtain ⟨W, w, hW₀, hW, _, hreal⟩ := exists_sine_inverse_germ (ι := ι) hc
  have hlim : Tendsto W (𝓝 0) (𝓝 0) := by
    simpa only [hW₀] using hW.continuousAt.tendsto
  have hnorm : ∀ᶠ z in 𝓝 0, W z ∈ Metric.ball 0 σ :=
    hlim.eventually (Metric.ball_mem_nhds _ hσ)
  obtain ⟨rComplex, hrComplex, hComplex⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hW.eventually_analyticAt.and hnorm)
  obtain ⟨rReal, hrReal, hReal⟩ := Metric.eventually_nhds_iff_ball.mp hreal
  refine ⟨min rComplex rReal, lt_min hrComplex hrReal, W, ?_, ?_, ?_⟩
  · intro z hz
    exact (hComplex z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  · intro z hz i
    have hz' := (hComplex z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
    exact ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm (W z) i)).trans_lt
      (mem_ball_zero_iff.mp hz')
  · intro x hx
    exact ⟨w x, hReal x (Metric.ball_subset_ball (min_le_right _ _) hx)⟩

/-- A jointly analytic extension of a finite-dimensional sine-parametrized
trace gives a jointly analytic extension of the original field near zero. -/
theorem exists_complex_analyticAt_of_sine_trace {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) {f : (ι → ℝ) → ℝ} {G : (ι → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0)
    (htr : ∀ᶠ u : ι → ℝ in 𝓝 0,
      G (fun i => (u i : ℂ)) = (f (fun i => c * Real.sin (2 * Real.pi * u i)) : ℂ)) :
    ∃ H : (ι → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ x : ι → ℝ in 𝓝 0, H (fun i => (x i : ℂ)) = (f x : ℂ) := by
  obtain ⟨W, w, hW₀, hW, hw, hreal⟩ := exists_sine_inverse_germ (ι := ι) hc
  refine ⟨G ∘ W, (show AnalyticAt ℂ G (W 0) by rwa [hW₀]).comp hW, ?_⟩
  filter_upwards [hw.eventually htr, hreal] with x hx hcoords
  simp only [Function.comp_apply, hcoords.1, hx, hcoords.2]

/-- The field before sine reparametrization is jointly real analytic. -/
theorem analyticAt_of_sine_trace {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) {f : (ι → ℝ) → ℝ} {G : (ι → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0)
    (htr : ∀ᶠ u : ι → ℝ in 𝓝 0,
      G (fun i => (u i : ℂ)) = (f (fun i => c * Real.sin (2 * Real.pi * u i)) : ℂ)) :
    AnalyticAt ℝ f 0 := by
  obtain ⟨H, hH, hreal⟩ := exists_complex_analyticAt_of_sine_trace hc hG htr
  have hi : AnalyticAt ℝ (fun x : ι → ℝ => fun i => (x i : ℂ)) 0 :=
    AnalyticAt.pi fun i => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _)
  have hH' : AnalyticAt ℝ H (fun i => ((0 : ι → ℝ) i : ℂ)) := by
    have he : (fun i => ((0 : ι → ℝ) i : ℂ)) = 0 := by ext; simp
    rw [he]
    exact hH.restrictScalars
  apply ((Complex.reCLM.analyticAt _).comp (hH'.comp hi)).congr
  filter_upwards [hreal] with x hx
  exact congrArg Complex.re hx

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
