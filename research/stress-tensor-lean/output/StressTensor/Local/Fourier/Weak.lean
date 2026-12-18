module

public import StressTensor.Ward.Domination
public import UniqueCFT.Conformal.VariationExpectation
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Weak convergence and just one second moment suffice to pass a
single sine-weighted insertion to the limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

def square (μ : FieldLaw) (g : RealTest) := ∫ ω : TemperedField, (ω g)^2 ∂μ.toMeasure

def pairing (μ : FieldLaw) (f g : RealTest) :=
  ∫ ω : TemperedField, Real.sin (ω f) * ω g ∂μ.toMeasure

theorem square_eq (μ : FieldLaw) (g : RealTest) :
    square μ g = mixedMoment μ (fun _ : Fin 2 => g) := by
  simp only [square, mixedMoment, Fin.prod_univ_two, sq]

theorem square_nonneg (μ : FieldLaw) (g : RealTest) : 0 ≤ square μ g :=
  integral_nonneg fun _ => sq_nonneg _

theorem square_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (g : RealTest) :
    Tendsto (fun a => square (rescaledFieldLaw ν a (z a)) g) (𝓝[>] 0)
      (𝓝 (square μ g)) := by
  simp only [square_eq]
  exact (hl.2 2 _).2.2

theorem pairing_integrable (hi : IntegrableFieldProducts μ) (f g : RealTest) :
    Integrable (fun ω : TemperedField => Real.sin (ω f) * ω g) μ.toMeasure :=
  (hi.eval g).abs.mono'
    (((Real.continuous_sin.comp (continuous_eval_const f)).mul (continuous_eval_const g)).aestronglyMeasurable)
    (.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))

variable {δ : ℝ}

def truncate (hδ : 0 < δ) (f g : RealTest) : TemperedField →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => Real.sin (ω f) * ω g / (1 + δ * |ω g|))
    (((Real.continuous_sin.comp (continuous_eval_const f)).mul (continuous_eval_const g)).div
      (continuous_const.add (continuous_const.mul (continuous_eval_const g).abs))
        (fun _ => by positivity)) δ⁻¹ fun ω => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + δ * |ω g|),
        abs_mul, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hδ]
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg (ω g)) (Real.abs_sin_le_one (ω f))) hδ.le]

theorem truncate_error (hi : IntegrableFieldProducts μ) (hδ : 0 < δ) (f g : RealTest) :
    |pairing μ f g - ∫ ω, truncate hδ f g ω ∂μ.toMeasure| ≤ δ * square μ g := by
  have h1 := pairing_integrable hi f g
  have h2 := (truncate hδ f g).integrable μ.toMeasure
  rw [pairing, ← integral_sub h1 h2, square, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs
    ((hi.sq_eval g).const_mul δ) fun ω => ?_)
  change |Real.sin (ω f) * ω g - Real.sin (ω f) * ω g / (1 + δ * |ω g|)| ≤ δ * (ω g)^2
  let a := Real.sin (ω f) * ω g
  let b := δ * |ω g|
  have hb : 0 ≤ b := by unfold b; positivity
  have ha : |a| ≤ |ω g| := by
    rw [show a = _ from rfl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have he : a - a / (1+b) = a*b/(1+b) := by field_simp; ring
  change |a - a / (1+b)| ≤ _
  rw [he, abs_div, abs_mul, abs_of_nonneg hb, abs_of_pos (by positivity : 0 < 1 + b)]
  refine (div_le_self (by positivity) (le_add_of_nonneg_right hb)).trans
    ((mul_le_mul_of_nonneg_right ha hb).trans_eq ?_)
  rw [show b = _ from rfl, mul_left_comm, ← sq, sq_abs]

theorem pairing_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (f g : RealTest) :
    Tendsto (fun a => pairing (rescaledFieldLaw ν a (z a)) f g) (𝓝[>] 0)
      (𝓝 (pairing μ f g)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (4 * (square μ g + 1))
  have hq := square_nonneg μ g
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (square μ g + 1) = ε/4 := by unfold δ; field_simp
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl.1.2 (truncate hd f g)
  filter_upwards [self_mem_nhdsWithin,
    (square_limit hl g).eventually_le_const (lt_add_one _),
    (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))] with a ha hq' h
  simp only [Real.dist_eq,id_eq] at h ⊢
  have h1 := truncate_error (Ward.rescaled_integrable ν ha (z a)) hd f g
  have h2 := truncate_error (Ward.integrable_products hl) hd f g
  rw [abs_lt] at h ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith only [h1, h2, h, he, hd, mul_le_mul_of_nonneg_left hq' hd.le]

end StressTensor.Local.Fourier
end
