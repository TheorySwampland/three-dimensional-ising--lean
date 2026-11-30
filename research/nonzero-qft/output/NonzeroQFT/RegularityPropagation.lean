module

public import NonzeroQFT.RegularityFourierBound
public import NonzeroQFT.RegularityThreeCircle
public import NonzeroQFT.RegularityAnalyticPullback
public import NonzeroQFT.RegularityTorus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-! Propagation of actual transverse Fourier coefficients along a complex line. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Function MeasureTheory Metric Set Complex
open scoped Topology

/-- Integrating a uniformly bounded holomorphic family against a finite measure preserves
holomorphy. Measurability is required only in the integration variable at each parameter. -/
theorem differentiableOn_integral_of_bounded_holomorphic {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsFiniteMeasure μ] {U : Set ℂ} (hU : IsOpen U)
    {H : ℂ → T → ℂ} {B : ℝ} (hH : ∀ t, DifferentiableOn ℂ (fun z => H z t) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (H z) μ) (hb : ∀ z ∈ U, ∀ t, ‖H z t‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∫ t, H z t ∂μ) U := by
  classical
  intro z hz
  have hu := hU.mem_nhds hz
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hu
  let ε := R/3
  have hε : 0 < ε := by dsimp [ε]; positivity
  let D := fun w t => deriv (fun v => H v t) w
  have hd {w : ℂ} (hw : w ∈ U) (t : T) : HasDerivAt (fun v => H v t) (D w t) w :=
    ((hH t).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  let q := fun w t => if w ∈ U then slope (fun v => H v t) z w else 0
  have hDm : AEStronglyMeasurable (D z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (f := q) (𝓝[≠] z)
    · intro w
      by_cases hw : w ∈ U
      · simpa only [q, ite_eq_left hw, slope_def_field, div_eq_mul_inv, Pi.mul_def, Pi.sub_def] using
          ((hm w hw).sub (hm z hz)).mul (aestronglyMeasurable_const (b := (w-z)⁻¹))
      · simp only [q, ite_eq_right hw, aestronglyMeasurable_const]
    · apply ae_of_all
      intro t
      apply (hd hz t).tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with w hw
      simp [q, hw]
  have hsub {w : ℂ} (hw : w ∈ ball z ε) : closedBall w ε ⊆ U := by
    refine (closedBall_subset_ball' ?_).trans hball
    have hw' := mem_ball.mp hw
    dsimp [ε] at *
    linarith
  have hwU {w : ℂ} (hw : w ∈ ball z ε) : w ∈ U := hsub hw (mem_closedBall_self hε.le)
  have hD {w : ℂ} (hw : w ∈ ball z ε) (t : T) : ‖D w t‖ ≤ B/ε :=
    norm_deriv_le_of_forall_mem_sphere_norm_le hε ((hH t).diffContOnCl_ball (hsub hw))
      (fun v hv => hb v (hsub hw (sphere_subset_closedBall hv)) t)
  have hint : Integrable (H z) μ := Integrable.of_bound (hm z hz) B (ae_of_all _ (hb z hz))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (ball_mem_nhds z hε) (eventually_of_mem hu hm) hint hDm
    (ae_of_all μ (fun t w hw => hD hw t)) (integrable_const (B/ε))
    (ae_of_all μ (fun t w hw => hd (hwU hw) t))
  exact h.2.differentiableAt.differentiableWithinAt

/-- The transverse Fourier coefficient, defined by its Haar integral, is holomorphic
in the displacement parameter with the same disk of definition. -/
theorem differentiableOn_fourierCoeff_of_bounded_holomorphic {U : Set ℂ} (hU : IsOpen U)
    {H : ℂ → UnitAddCircle → ℂ} {B : ℝ} (hH : ∀ t, DifferentiableOn ℂ (fun z => H z t) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (H z) AddCircle.haarAddCircle)
    (hb : ∀ z ∈ U, ∀ t, ‖H z t‖ ≤ B) (k : ℤ) :
    DifferentiableOn ℂ (fun z => fourierCoeff (H z) k) U := by
  apply differentiableOn_integral_of_bounded_holomorphic (B := B) hU
    (H := fun z t => fourier (-k) t * H z t)
  · exact fun t => (hH t).const_mul _
  · exact fun z hz => (fourier (-k)).continuous.aestronglyMeasurable.mul (hm z hz)
  · intro z hz t
    simpa [norm_mul, fourier_apply] using hb z hz t

/-- Decay of the Fourier coefficients on the inner parameter circle propagates to
parameter one. The interpolation weight is uniform in the Fourier index. -/
theorem norm_fourierCoeff_le_of_three_circle {H : ℂ → UnitAddCircle → ℂ}
    {A B r γ : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hA : 0 ≤ A)
    {U : Set ℂ} (hU : IsOpen U) (hdisc : closedBall 0 4 ⊆ U)
    (hH : ∀ t, DifferentiableOn ℂ (fun z => H z t) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (H z) AddCircle.haarAddCircle)
    (hb : ∀ z ∈ U, ∀ t, ‖H z t‖ ≤ B)
    (hin : ∀ z : ℂ, ‖z‖ = r → ∀ k : ℤ, ‖fourierCoeff (H z) k‖ ≤ A * Real.exp (-γ * |(k : ℝ)|))
    (k : ℤ) :
    ‖fourierCoeff (H 1) k‖ ≤ (A ^ threeCircleWeight r * B ^ (1 - threeCircleWeight r)) *
      Real.exp (-(threeCircleWeight r * γ) * |(k : ℝ)|) := by
  have hd := differentiableOn_fourierCoeff_of_bounded_holomorphic hU hH hm hb k
  apply (norm_one_le_exp_of_three_circle hr hr₁ hA
    (hd.diffContOnCl_ball hdisc)
    (fun z hz => hin z hz k) ?_).trans_eq
  · rw [neg_mul]
  · intro z hz
    have hz' : z ∈ U := hdisc (by simpa using hz.le)
    have hnorm (t : UnitAddCircle) : ‖fourier (-k) t * H z t‖ ≤ B := by
      simpa [norm_mul, fourier_apply] using hb z hz' t
    simpa [fourierCoeff, smul_eq_mul] using
      norm_integral_le_of_norm_le_const (ae_of_all AddCircle.haarAddCircle hnorm)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem mFourierCoeff_eval_unit (f : UnitAddCircle → ℂ) (n : Unit → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x : UnitAddTorus Unit => f (x ())) n = fourierCoeff f (n ()) := by
  have hdefault : (default : Unit) = () := rfl
  have hvolume : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := rfl
  have H := (measurePreserving_funUnique (AddCircle.haarAddCircle (T := (1 : ℝ))) Unit).integral_comp'
    (fun t => fourier (-(n ())) t * f t)
  simpa only [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Fintype.prod_unique, Pi.neg_apply, smul_eq_mul, fourierCoeff, volume_pi,
    MeasurableEquiv.funUnique_apply, hdefault, hvolume] using H

/-- One common exponential Fourier bound produces one complex disk radius and one
modulus bound for the physical transverse functions in scaled sine coordinates. -/
theorem exists_uniform_transverse_extension_of_fourierCoeff_decay {A γ c : ℝ}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hc : 0 < c) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ (h : UnitAddCircle → ℂ) (f : ℝ → ℂ), Continuous h →
      (∀ k : ℤ, ‖fourierCoeff h k‖ ≤ A * Real.exp (-γ * |(k : ℝ)|)) →
      (∀ t : ℝ, h t = f (c * Real.sin (2 * Real.pi * t))) →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ M) ∧
        ∀ x : ℝ, |x| < ρ → G x = f x := by
  obtain ⟨σ,hσ,M,hM,hq⟩ := exists_uniform_analytic_extension_of_mFourierCoeff_decay
    (d := Unit) hA hγ
  obtain ⟨ρ,hρ,W,hW,hWmap,hWreal⟩ := exists_analytic_sine_inverse_chart (ι := Unit) hc hσ
  refine ⟨ρ,hρ,M,hM,fun h f hh hcoef htrace => ?_⟩
  let h' : C(UnitAddTorus Unit, ℂ) := ⟨fun x => h (x ()), hh.comp (continuous_apply ())⟩
  have hcoef' (n : Unit → ℤ) (i : Unit) :
      ‖UnitAddTorus.mFourierCoeff h' n‖ ≤ A * Real.exp (-γ * |(n i : ℝ)|) := by
    cases i
    exact (mFourierCoeff_eval_unit h n).symm ▸ hcoef (n ())
  obtain ⟨P,hP,hPb,hPtrace⟩ := hq h' hcoef'
  let L := fun z : ℂ => fun _ : Unit => z
  have hL (z : ℂ) : AnalyticAt ℂ L z := AnalyticAt.pi fun _ => analyticAt_id
  have hball {z : ℂ} (hz : z ∈ ball 0 ρ) : L z ∈ ball 0 ρ := by
    simpa [L] using hz
  refine ⟨P ∘ W ∘ L, ?_, fun z hz => hPb _ (hWmap _ (hball hz)), ?_⟩
  · intro z hz
    exact ((hP _ (hWmap _ (hball hz))).comp (hW _ (hball hz))).comp (hL z)
  · intro x hx
    obtain ⟨u,hu,hsin⟩ := hWreal (fun _ => x) (by simpa [mem_ball_zero_iff] using hx)
    change P (W (fun _ => (x : ℂ))) = f x
    rw [hu, hPtrace u]
    exact (htrace (u ())).trans (congrArg f (congrFun hsin ()))

/-- A transverse real coordinate at the endpoint of a complex displacement line has
a bounded disk extension. Its radius and bound are common to all families with the
given inner radius, decay rate, modulus bounds, and real sine scale. -/
theorem exists_uniform_transverse_extension_of_three_circle {A B r γ c : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ) (hc : 0 < c) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ (U : Set ℂ) (H : ℂ → UnitAddCircle → ℂ) (f : ℝ → ℂ),
      IsOpen U → closedBall 0 4 ⊆ U →
      (∀ t, DifferentiableOn ℂ (fun z => H z t) U) →
      (∀ z ∈ U, AEStronglyMeasurable (H z) AddCircle.haarAddCircle) →
      (∀ z ∈ U, ∀ t, ‖H z t‖ ≤ B) →
      (∀ z : ℂ, ‖z‖ = r → ∀ k : ℤ, ‖fourierCoeff (H z) k‖ ≤ A * Real.exp (-γ * |(k : ℝ)|)) →
      Continuous (H 1) → (∀ t : ℝ, H 1 t = f (c * Real.sin (2 * Real.pi * t))) →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ M) ∧
        ∀ x : ℝ, |x| < ρ → G x = f x := by
  have hα := (threeCircleWeight_mem_Ioo hr hr₁).1
  obtain ⟨ρ,hρ,M,hM,hsyn⟩ := exists_uniform_transverse_extension_of_fourierCoeff_decay
    (A := A ^ threeCircleWeight r * B ^ (1 - threeCircleWeight r))
    (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) (mul_pos hα hγ) hc
  refine ⟨ρ,hρ,M,hM,fun U H f hU hdisc hH hm hb hin hcont htrace => ?_⟩
  exact hsyn (H 1) f hcont (norm_fourierCoeff_le_of_three_circle hr hr₁ hA hU hdisc hH hm hb hin) htrace

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
