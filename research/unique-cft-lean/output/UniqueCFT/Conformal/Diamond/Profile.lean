module

public import UniqueCFT.Conformal.Diamond.Motion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Compact nonnegative test profiles. Scaling the profile preserves
its total mass. The extra scalar factor in the finite dilation belongs
to the magnetic weight alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Filter

/-- A rescaled test window before a displacement of its center. -/
structure Profile where
  test : RealTest
  nonnegative : ∀ x, 0 ≤ test x
  mass : (∫ x, test x) = 1
  compact : HasCompactSupport (test : Point 2 → ℝ)

/-- The probability window associated to an actual scalar density. -/
def Profile.shape (p : Profile) : Shape where
  μ := volume.withDensity fun x => ENNReal.ofReal (p.test x)
  probability := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal p.test.integrable (Eventually.of_forall p.nonnegative),
      p.mass, ENNReal.ofReal_one]
  compact := by
    refine ⟨tsupport p.test, p.compact,
      (ae_withDensity_iff p.test.continuous.measurable.ennreal_ofReal).mpr ?_⟩
    refine Eventually.of_forall fun x hx => subset_tsupport _ ?_
    exact fun hz => hx (by rw [hz, ENNReal.ofReal_zero])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Profile.integral_shape (p : Profile) (F : Point 2 → E) :
    (∫ z, F z ∂p.shape.μ) = ∫ z, p.test z • F z := by
  unfold shape
  rw [integral_withDensity_eq_integral_toReal_smul p.test.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.nonnegative _)]

/-- Dilate a scalar density using the inverse volume Jacobian. -/
def pushScale (h : ℝ) (f : RealTest) : RealTest :=
  if hh : 0 < h then (h^3)⁻¹ • dilateTest h⁻¹ (inv_pos.mpr hh) f else 0

theorem pushScale_apply {h : ℝ} (hh : 0 < h) (f : RealTest) (x : Point 2) :
    pushScale h f x = (h^3)⁻¹ * f (h⁻¹ • x) := by
  rw [pushScale, dite_eq_left hh]
  rfl

/-- Exact change of variables against a vector-valued test. -/
theorem integral_pushScale {h : ℝ} (hh : 0 < h) (f : RealTest) (F : Point 2 → E) :
    (∫ x, pushScale h f x • F x) = ∫ z, f z • F (h • z) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : Point 2 => f z • F (h • z)) hh.le
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [smul_inv_smul₀ hh.ne', hd] at he
  simp only [pushScale_apply hh, mul_smul, integral_smul]
  rw [he, inv_smul_smul₀ (pow_ne_zero _ hh.ne')]

/-- Finite real dilation test in magnetic units. -/
def scaleTest (Δ t : ℝ) (f : RealTest) : RealTest :=
  Real.exp (t * Δ) • pushScale (Real.exp t) f

@[simp] theorem scaleTest_zero (Δ : ℝ) (f : RealTest) : scaleTest Δ 0 f = f := by
  ext x
  simp [scaleTest, pushScale_apply zero_lt_one]

theorem integral_scaleTest (Δ t : ℝ) (p : Profile) {h : ℝ} (hh : 0 < h)
    (F : Point 2 → E) :
    (∫ x, scaleTest Δ t (pushScale h p.test) x • F x) =
      ∫ z, movingTest F Δ dilation (h,t,z) ∂p.shape.μ := by
  simp only [scaleTest, smul_apply, smul_eq_mul, mul_smul, integral_smul,
    integral_pushScale (Real.exp_pos t), integral_pushScale hh, movingTest, dilation]
  rw [p.integral_shape]
  simp only [smul_comm (Real.exp t) h]

end UniqueCFT.Diamond
end
