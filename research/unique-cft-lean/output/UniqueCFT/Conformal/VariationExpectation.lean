module

public import UniqueCFT.Conformal.CharacteristicDerivative
public import UniqueCFT.Conformal.VariationDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Absolute-value estimates for the cosine functional. Nonnegativity
of the two-point function on nonnegative tests bounds the error after
linearization, without any pointwise positivity assumption on a field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- Positivity of the two-point pairing on nonnegative smearings. -/
def NonnegFieldPairs (μ : FieldLaw) : Prop :=
  ∀ u v : RealTest, (∀ y, 0 ≤ u y) → (∀ y, 0 ≤ v y) →
    0 ≤ ∫ ω : TemperedField, ω u * ω v ∂μ.toMeasure

variable {μ : FieldLaw}

theorem IntegrableFieldProducts.eval (hμ : IntegrableFieldProducts μ) (u : RealTest) :
    Integrable (fun ω : TemperedField => ω u) μ.toMeasure := by
  simpa only [Fin.prod_univ_one] using hμ 1 (fun _ => u)

theorem IntegrableFieldProducts.sq_eval (hμ : IntegrableFieldProducts μ) (u : RealTest) :
    Integrable (fun ω : TemperedField => (ω u) ^ 2) μ.toMeasure := by
  simpa only [Fin.prod_univ_two, sq] using hμ 2 (fun _ => u)

/-- Polarization with χ ± u compares the variances of signed tests with
those of their pointwise majorants. -/
theorem NonnegFieldPairs.second_moment_le (hp : NonnegFieldPairs μ)
    (hμ : IntegrableFieldProducts μ) {u χ : RealTest} (hu : ∀ y, |u y| ≤ χ y) :
    (∫ ω : TemperedField, (ω u) ^ 2 ∂μ.toMeasure) ≤
      ∫ ω : TemperedField, (ω χ) ^ 2 ∂μ.toMeasure := by
  have h := hp (χ - u) (χ + u)
    (fun y => sub_nonneg.mpr (abs_le.mp (hu y)).2)
    (fun y => neg_le_iff_add_nonneg'.mp (abs_le.mp (hu y)).1)
  simp_rw [map_sub, map_add, show ∀ x y : ℝ, (x - y) * (x + y) = x ^ 2 - y ^ 2 by
    intros; ring] at h
  rw [integral_sub (hμ.sq_eval χ) (hμ.sq_eval u)] at h
  exact sub_nonneg.mp h

theorem NonnegFieldPairs.first_moment_le (hp : NonnegFieldPairs μ)
    (hμ : IntegrableFieldProducts μ) {u χ : RealTest} (hu : ∀ y, |u y| ≤ χ y) :
    (∫ ω : TemperedField, |ω u| ∂μ.toMeasure) ≤
      1 + ∫ ω : TemperedField, (ω χ) ^ 2 ∂μ.toMeasure := by
  have h1 : Integrable (fun _ : TemperedField => (1 : ℝ)) μ.toMeasure := integrable_const _
  calc
    _ ≤ ∫ ω : TemperedField, 1 + (ω u) ^ 2 ∂μ.toMeasure := by
      apply integral_mono (hμ.eval u).abs (h1.add (hμ.sq_eval u))
      intro ω
      change |ω u| ≤ 1 + (ω u) ^ 2
      nlinarith [sq_nonneg (|ω u| - 1), sq_abs (ω u)]
    _ = 1 + ∫ ω : TemperedField, (ω u) ^ 2 ∂μ.toMeasure := by
      rw [integral_add h1 (hμ.sq_eval u)]
      simp
    _ ≤ _ := add_le_add_right (hp.second_moment_le hμ hu) _

theorem integrable_cos_eval (μ : FieldLaw) (u : RealTest) :
    Integrable (fun ω : TemperedField => Real.cos (ω u)) μ.toMeasure :=
  (integrable_const (1 : ℝ)).mono'
    (Real.continuous_cos.comp (continuous_eval_const u)).measurable.aestronglyMeasurable
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

/-- A pointwise test error controlled by a positive multiple of χ
produces a cosine error linear in the same multiple. -/
theorem NonnegFieldPairs.cosine_error (hp : NonnegFieldPairs μ)
    (hμ : IntegrableFieldProducts μ) {u v χ : RealTest} {A : ℝ} (hA : 0 < A)
    (h : ∀ y, |u y - v y| ≤ A * χ y) :
    |fieldCosine μ u - fieldCosine μ v| ≤ A *
      (1 + ∫ ω : TemperedField, (ω χ) ^ 2 ∂μ.toMeasure) := by
  let w : RealTest := A⁻¹ • (u - v)
  have hw : ∀ y, |w y| ≤ χ y := by
    intro y
    simp only [w, smul_apply, smul_eq_mul, sub_apply,
      abs_mul, abs_of_pos (inv_pos.mpr hA)]
    exact (inv_mul_le_iff₀ hA).mpr (h y)
  rw [fieldCosine_eq_integral, fieldCosine_eq_integral,
    ← integral_sub (integrable_cos_eval μ u) (integrable_cos_eval μ v)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ ω : TemperedField, A * |ω w| ∂μ.toMeasure := by
      apply integral_mono ((integrable_cos_eval μ u).sub (integrable_cos_eval μ v)).abs
        ((hμ.eval w).abs.const_mul A)
      intro ω
      have hs : ω u - ω v = A * ω w := by
        rw [show w = A⁻¹ • (u - v) from rfl, map_smul, map_sub, smul_eq_mul,
          mul_inv_cancel_left₀ hA.ne']
      change |Real.cos (ω u) - Real.cos (ω v)| ≤ A * |ω w|
      simpa only [hs, abs_mul, abs_of_pos hA] using Real.abs_cos_sub_cos_le (ω u) (ω v)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hp.first_moment_le hμ hw) hA.le

theorem hasDerivAt_fieldCosine_line (hμ : IntegrableFieldProducts μ) (f g : RealTest) :
    HasDerivAt (fun t : ℝ => fieldCosine μ (f + t • g))
      (-(∫ ω : TemperedField, Real.sin (ω f) * ω g ∂μ.toMeasure)) 0 := by
  simpa only [weightedCosine, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero,
    cosineJet_succ, show ∀ x, cosineJet 0 x = Real.cos x by simp [cosineJet], Nat.cast_zero, zero_mul, add_zero, mul_one, neg_mul,
    integral_neg, fieldCosine_eq_integral] using
    hasDerivAt_weightedCosine hμ 0 f g (fun _ : Fin 0 => 0)

end UniqueCFT
end
