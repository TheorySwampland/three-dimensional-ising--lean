module

public import UniqueCFT.Conformal.Domain.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Hilbert-space estimate behind a sharp-time magnetic slice.
The initial and receiving readings may be contractions into their
respective square-integrable random variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two readings of Hilbert vectors on a probability space. The second
one factors through the receiving slice, which may be an arbitrary
measurable space. -/
structure TwoSlice (μ : Measure Ω) (p : Ω → X)
    (E : Type*) [NormedAddCommGroup E] where
  read : E → Ω → ℂ
  future : E → X → ℂ
  observed : Measurable p
  measurable : ∀ x, Measurable (future x)
  leading : ∀ x, Integrable (fun ω => ‖read x ω‖ ^ 2) μ ∧
    (∫ ω, ‖read x ω‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2
  receiving : ∀ x, Integrable (fun ω => ‖future x (p ω)‖ ^ 2) μ ∧
    (∫ ω, ‖future x (p ω)‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2

namespace TwoSlice

variable {μ : Measure Ω} {p : Ω → X} (T : TwoSlice μ p E)
variable {F : Ω → ℝ} {B : ℝ} {x y : E}

/-- Matrix elements of a spatial multiplication followed by the heat
step, in the two-slice law. -/
def Pairs (F : Ω → ℝ) (x y : E) : Prop :=
  ∀ z : E, ⟪z, y⟫_ℂ = ∫ ω, conj (T.read z ω) * (F ω : ℂ) * T.future x (p ω) ∂μ

/-- Testing against the output vector absorbs its own squared norm.
Only a second moment of the observed source is used. -/
theorem norm_le (h : T.Pairs F x y) (hm : Measurable F)
    (hb : ConditionalSecond μ p F B) (hB : 0 ≤ B) : ‖y‖ ≤ B * ‖x‖ := by
  obtain ⟨hz, hz'⟩ := T.leading y
  obtain ⟨hx, hx'⟩ := T.receiving x
  obtain ⟨hi, hi'⟩ := hb.weighted T.observed hm ((T.measurable x).norm.pow_const 2)
    (fun _ => sq_nonneg _) hx
  have he : ‖y‖ ^ 2 ≤
      ((∫ ω, ‖T.read y ω‖ ^ 2 ∂μ) +
        ∫ ω, F ω ^ 2 * ‖T.future x (p ω)‖ ^ 2 ∂μ) / 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, h,
      ← integral_add hz hi, ← integral_div]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hz.add hi).div_const 2)
    refine Eventually.of_forall fun ω => ?_
    change ‖conj (T.read y ω) * (F ω : ℂ) * T.future x (p ω)‖ ≤
      (‖T.read y ω‖ ^ 2 + F ω ^ 2 * ‖T.future x (p ω)‖ ^ 2) / 2
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      ← sq_abs (F ω)]
    nlinarith only [sq_nonneg (‖T.read y ω‖ - |F ω| * ‖T.future x (p ω)‖)]
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow]
  linarith only [he, hz', hi', mul_le_mul_of_nonneg_left hx' (sq_nonneg B)]

/-- A finite partition of the spatial test costs the sum of its cell
estimates. Neither independence nor a disjointness assumption is used. -/
theorem norm_sum_le {ι : Type*} {I : Finset ι} {F : ι → Ω → ℝ} {b : ι → ℝ}
    {z : ι → E} (he : y = ∑ i ∈ I, z i)
    (hp : ∀ i ∈ I, T.Pairs (F i) x (z i))
    (hm : ∀ i ∈ I, Measurable (F i))
    (hb : ∀ i ∈ I, ConditionalSecond μ p (F i) (b i))
    (hn : ∀ i ∈ I, 0 ≤ b i) (hc : (∑ i ∈ I, b i) ≤ B) :
    ‖y‖ ≤ B * ‖x‖ := by
  rw [he]
  refine (_root_.norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi =>
    T.norm_le (hp i hi) (hm i hi) (hb i hi) (hn i hi))).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end TwoSlice
end UniqueCFT.Diamond.Domain
end
