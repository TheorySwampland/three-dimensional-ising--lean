module

public import UniqueCFT.Conformal.Domain.Conditional
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The conditional square estimate is equivalent to bounded continuous
tests on the receiving record and bounded truncations of the square on
the source. These tests are stable under weak convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]

/-- Joint bounded tests, in a form requiring no integrability assumption
on the untruncated variables. -/
def SquareTest (μ : Measure Ω) (p : Ω → X) (F : Ω → ℝ) (B : ℝ) : Prop :=
  ∀ g : X → ℝ, Continuous g → (∀ x, g x ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
    (∫ ω, min (F ω ^ 2) k * g (p ω) ∂μ) ≤ B^2 * ∫ ω, g (p ω) ∂μ

variable [OpensMeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → X} {F : Ω → ℝ} {B : ℝ}

theorem truncated_integrable (hp : Measurable p) (hF : Measurable F)
    {g : X → ℝ} (hg : Continuous g) (hu : ∀ x, g x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun ω => min (F ω ^ 2) k * g (p ω)) μ := by
  apply Integrable.of_bound (((hF.pow_const 2).min measurable_const).mul
    (hg.measurable.comp hp)).aestronglyMeasurable k
  refine Eventually.of_forall fun ω => ?_
  have ht : 0 ≤ min (F ω ^ 2) k := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  change ‖min (F ω ^ 2) k * g (p ω)‖ ≤ (k : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht (hu _).1)]
  exact (mul_le_of_le_one_right ht (hu _).2).trans (min_le_right _ _)

theorem ConditionalSecond.squareTest (h : ConditionalSecond μ p F B) (hp : Measurable p)
    (hF : Measurable F) : SquareTest μ p F B := by
  intro g hg hu k
  have hi : Integrable (fun ω => g (p ω)) μ := Integrable.of_bound
    (hg.measurable.comp hp).aestronglyMeasurable 1 (Eventually.of_forall fun ω =>
      by rw [Real.norm_eq_abs, abs_of_nonneg (hu _).1]; exact (hu _).2)
  obtain ⟨hi', he⟩ := h.weighted hp hF hg.measurable (fun _ => (hu _).1) hi
  exact (integral_mono (truncated_integrable hp hF hg hu k) hi'
    (fun _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hu _).1)).trans he

/-- Untruncate the first coordinate by monotone convergence, retaining
the full strength of the conditional bound. -/
theorem SquareTest.untruncate (h : SquareTest μ p F B) (hp : Measurable p)
    (hF : Measurable F) {g : X → ℝ} (hg : Continuous g) (hu : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫⁻ ω, ENNReal.ofReal (F ω ^ 2 * g (p ω)) ∂μ) ≤
      ENNReal.ofReal (B^2 * ∫ ω, g (p ω) ∂μ) := by
  let G := fun (k : ℕ) (ω : Ω) => ENNReal.ofReal (min (F ω ^ 2) k * g (p ω))
  have he (ω : Ω) : ENNReal.ofReal (F ω ^ 2 * g (p ω)) = ⨆ k, G k ω := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_nat_ge (F ω ^ 2)
      exact le_iSup_of_le k (by simp only [G, min_eq_left hk, le_refl])
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hu _).1)
  have hm (k : ℕ) : Measurable (G k) :=
    (((hF.pow_const 2).min measurable_const).mul (hg.measurable.comp hp)).ennreal_ofReal
  have hmono : Monotone G := fun _ _ hk _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl (Nat.cast_le.mpr hk)) (hu _).1)
  simp_rw [he]
  rw [lintegral_iSup hm hmono]
  refine iSup_le fun k => ?_
  have hn : 0 ≤ᵐ[μ] (fun ω => min (F ω ^ 2) k * g (p ω)) :=
    Eventually.of_forall fun _ => mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _)) (hu _).1
  unfold G
  rw [← ofReal_integral_eq_lintegral_ofReal (truncated_integrable hp hF hg hu k) hn]
  exact ENNReal.ofReal_le_ofReal (h g hg hu k)

end UniqueCFT.Diamond.Domain
end
