module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Exponential decay of torus Fourier coefficients from separate bounded strip extensions,
as in equation (A24) of the rotation audit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Function MeasureTheory Set Complex
open scoped Topology

private theorem integral_eq_shift_of_strip {γ y : ℝ} (hy : |y| < γ)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z | |z.im| < γ})
    {g : UnitAddCircle → ℂ} (hreal : ∀ t : ℝ, G t = g t) :
    (∫ x : ℝ in 0..1, G x) = ∫ x : ℝ in 0..1, G (x + y * I) := by
  let S := {z : ℂ | |z.im| < γ}
  have hγ := (abs_nonneg y).trans_lt hy
  have hopen : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hconv : Convex ℝ S := by
    have heq : S = Complex.im ⁻¹' Metric.ball 0 γ := by
      ext z
      simp [S]
    rw [heq]
    exact (convex_ball (0 : ℝ) γ).linear_preimage Complex.imCLM.toLinearMap
  have ha : AnalyticOnNhd ℂ G S := hG.analyticOnNhd hopen
  have hshift : AnalyticOnNhd ℂ (fun z => G (z+1)) S := fun z hz =>
    (ha (z+1) (by simpa [S] using hz)).fun_comp (f := fun w : ℂ => w + 1)
      (show AnalyticAt ℂ (fun w : ℂ => w + 1) z from analyticAt_id.add analyticAt_const)
  have hmap : MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {(0 : ℂ)}ᶜ := fun _ hs he => hs (by simpa using he)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := (0 : ℝ))).tendsto_nhdsWithin hmap
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G (z+1) = G z := by
    refine ht.frequently (.of_forall fun x => ?_)
    rw [← ofReal_one, ← ofReal_add, hreal, hreal, AddCircle.coe_add_period]
  have hp := hshift.eqOn_of_preconnected_of_frequently_eq ha hconv.isPreconnected
    (show (0 : ℂ) ∈ S by simpa [S] using hγ) hfreq
  have hseg {t : ℝ} (ht : t ∈ uIcc 0 y) : |t| < γ :=
    lt_of_le_of_lt (abs_le.mpr (uIcc_subset_Icc
      (show (0 : ℝ) ∈ Icc (-|y|) |y| from ⟨by linarith [abs_nonneg y], abs_nonneg y⟩)
      (abs_le.mp (le_refl |y|)) ht)) hy
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (0 : ℂ)
    ⟨1,y⟩ (hG.mono (fun z hz => hseg hz.2))
  have hside : (∫ t : ℝ in 0..y, G (1 + t * I)) = ∫ t : ℝ in 0..y, G (t * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change G (1 + (t : ℂ) * I) = G ((t : ℂ) * I)
    rw [add_comm]
    exact hp (by simpa [S] using hseg ht)
  simp only [zero_re, zero_im, ofReal_zero, ofReal_one, zero_mul, add_zero, zero_add, hside,
    add_sub_cancel_right, sub_eq_zero] at hrect
  exact hrect

/-- A bounded holomorphic extension of a unit-circle function to the open horizontal
strip of half-width `γ` bounds every Fourier coefficient after shifting by either sign of `b`. -/
theorem norm_fourierCoeff_le_of_strip {f : UnitAddCircle → ℂ} {F : ℂ → ℂ}
    {B γ b : ℝ} (hb : 0 < b) (hbγ : b < γ) (k : ℤ)
    (hF : DifferentiableOn ℂ F {z | |z.im| < γ})
    (hbound : ∀ z : ℂ, |z.im| < γ → ‖F z‖ ≤ B) (hreal : ∀ t : ℝ, F t = f t) :
    ‖fourierCoeff f k‖ ≤ B * Real.exp (-2 * Real.pi * b * |(k : ℝ)|) := by
  let y := if 0 ≤ (k : ℝ) then -b else b
  have hy : |y| < γ := by
    dsimp [y]; split <;> simpa [abs_of_pos hb] using hbγ
  let a : ℂ := 2 * (Real.pi : ℂ) * I * (-k : ℤ)
  let G := fun z : ℂ => exp (a * z) * F z
  have hG : DifferentiableOn ℂ G {z | |z.im| < γ} :=
    (show Differentiable ℂ (fun z : ℂ => exp (a * z)) by fun_prop).differentiableOn.mul hF
  have htrace (t : ℝ) : G t = fourier (-k) (t : UnitAddCircle) * f t := by
    simp only [G, a, hreal, fourier_coe_apply, ofReal_one, div_one]
  have hshift := integral_eq_shift_of_strip (g := fun t => fourier (-k) t * f t) hy hG htrace
  have heq : fourierCoeff f k = ∫ t : ℝ in 0..1, G (t + y * I) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, ← hshift]
    simp only [div_one, one_smul, zero_add]
    exact intervalIntegral.integral_congr fun t _ => (htrace t).symm
  rw [heq]
  have hnorm (t : ℝ) : ‖G (t + y * I)‖ ≤ B * Real.exp (-2 * Real.pi * b * |(k : ℝ)|) := by
    have him : ((t : ℂ) + y * I).im = y := by simp
    have hre : (a * ((t : ℂ) + y * I)).re = -2 * Real.pi * b * |(k : ℝ)| := by
      simp [a, Complex.mul_re, Complex.mul_im, y]
      split_ifs with hk
      · rw [abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast hk)]; ring
      · rw [abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast lt_of_not_ge hk)]; ring
    rw [show G ((t : ℂ) + y * I) = _ from rfl, norm_mul, Complex.norm_exp, hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _ (by rwa [him])) (Real.exp_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun t _ => hnorm t)

-- Use the same normalized Haar measure that defines `mFourierCoeff`.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Averaging over translations in a coordinate turns a torus integral into the
integral of its coordinate averages. -/
private theorem integral_eq_integral_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : UnitAddTorus ι → ℂ) (hc : Continuous H) (i : ι) :
    (∫ x, H x) = ∫ x, ∫ t : UnitAddCircle, H (update x i t) := by
  let K := fun (t : UnitAddCircle) (x : UnitAddTorus ι) => H (x + Pi.single i t)
  have hK : Continuous K.uncurry := by
    apply hc.comp
    apply continuous_snd.add
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Pi.single] using (continuous_fst : Continuous (Prod.fst : UnitAddCircle × UnitAddTorus ι → _))
    · simpa [Pi.single_eq_of_ne hj] using
        (continuous_const : Continuous (fun _ : UnitAddCircle × UnitAddTorus ι => (0 : UnitAddCircle)))
  calc
    (∫ x, H x) = ∫ t : UnitAddCircle, ∫ x, K t x := by
      simp only [K, integral_add_right_eq_self, integral_const, probReal_univ, one_smul]
    _ = ∫ x, ∫ t : UnitAddCircle, K t x :=
      integral_integral_swap_of_hasCompactSupport hK (.of_compactSpace _)
    _ = ∫ x, ∫ t : UnitAddCircle, H (update x i t) := by
      apply integral_congr_ae
      filter_upwards with x
      have heq (t : UnitAddCircle) : x + Pi.single i t = update x i (t + x i) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [add_comm]
        · simp [hj, Pi.single_eq_of_ne]
      simpa only [K, heq] using integral_add_right_eq_self (fun t => H (update x i t)) (x i)

/-- Each bounded holomorphic coordinate strip gives exponential decay, at the
corresponding integer frequency, of the same multivariate Fourier coefficient. -/
theorem norm_mFourierCoeff_le_of_strip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) {B γ b : ℝ} (hb : 0 < b) (hbγ : b < γ)
    (k : ι → ℤ) (i : ι) (hstrip : ∀ x : UnitAddTorus ι, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z | |z.im| < γ} ∧ (∀ z : ℂ, |z.im| < γ → ‖F z‖ ≤ B) ∧
      ∀ t : ℝ, F t = f (update x i (t : UnitAddCircle))) :
    ‖UnitAddTorus.mFourierCoeff f k‖ ≤ B * Real.exp (-2 * Real.pi * b * |(k i : ℝ)|) := by
  let H := fun x : UnitAddTorus ι => UnitAddTorus.mFourier (-k) x * f x
  have hc : Continuous H := (UnitAddTorus.mFourier (-k)).continuous.mul hf
  change ‖∫ x, H x‖ ≤ _
  rw [integral_eq_integral_update H hc i]
  suffices hs : ∀ x : UnitAddTorus ι, ‖∫ t : UnitAddCircle, H (update x i t)‖ ≤
      B * Real.exp (-2 * Real.pi * b * |(k i : ℝ)|) by
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus ι))) (ae_of_all _ hs)
  intro x
  let c := ∏ j ∈ Finset.univ.erase i, fourier (-k j) (x j)
  have hcnorm : ‖c‖ = 1 := by simp [c, norm_prod]
  have hfactor (t : UnitAddCircle) :
      H (update x i t) = c * (fourier (-k i) t * f (update x i t)) := by
    dsimp only [H]
    rw [← mul_assoc]
    congr 1
    change (∏ j, fourier (-k j) (update x i t j)) = c * fourier (-k i) t
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hfactor, integral_const_mul]
  rw [norm_mul, hcnorm, one_mul]
  obtain ⟨F,hF,hB,htrace⟩ := hstrip x
  exact norm_fourierCoeff_le_of_strip (f := fun t => f (update x i t)) hb hbγ (k i) hF hB htrace

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
