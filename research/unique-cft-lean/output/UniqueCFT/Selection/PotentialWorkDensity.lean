module

public import UniqueCFT.Selection.PotentialCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The density of angular work is −u ρ'(u). Its power-law part
dominates the angular table, and a vanishing boundary term gives exact
normalization even for exponents below one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Interval ContDiff

/-- Angular work density, written without a singular derivative at zero. -/
def workDensity (p u : ℝ) : ℝ :=
  (1 - p) * powerDensity p u - (angleMass p)⁻¹ * (u ^ p * deriv angleCut u)

/-- The dilation flux u ρ(u), continuously extended at zero. -/
def angleFlux (p u : ℝ) : ℝ := (angleMass p)⁻¹ * (u ^ p * angleCut u)

variable {p u : ℝ}

theorem workDensity.deriv_eq (p : ℝ) (hu : 0 < u) :
    workDensity p u = -u * deriv (powerDensity p) u := by
  have hx := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')
  have hg := (angleCut.smooth.differentiable (by simp) u).hasDerivAt
  have hd := (hx.mul hg).const_mul (angleMass p)⁻¹
  simp only [Pi.mul_apply] at hd
  unfold workDensity powerDensity
  rw [hd.deriv, Real.rpow_sub_one hu.ne' (p - 1), Real.rpow_sub_one hu.ne' p]
  field_simp
  ring

theorem angleFlux.hasDerivAt (p : ℝ) (hu : 0 < u) :
    HasDerivAt (angleFlux p) (powerDensity p u - workDensity p u) u := by
  have hx := Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')
  have hg := (angleCut.smooth.differentiable (by simp) u).hasDerivAt
  unfold angleFlux workDensity powerDensity
  convert (hx.mul hg).const_mul (angleMass p)⁻¹ using 1
  ring

theorem workDensity.integrable (hp : 0 < p) :
    IntervalIntegrable (workDensity p) volume 0 1 := by
  have hc := (Real.continuous_rpow_const hp.le).mul
    (angleCut.smooth.continuous_deriv (by simp))
  exact ((powerDensity.angleDensity hp).integrable.const_mul (1 - p)).sub
    ((hc.intervalIntegrable 0 1 (μ := volume)).const_mul (angleMass p)⁻¹)

/-- Integration by parts does not require the derivative at zero. -/
theorem workDensity.mass (hp : 0 < p) : (∫ u in (0 : ℝ)..1, workDensity p u) = 1 := by
  have hi := (powerDensity.angleDensity hp).integrable
  have hj := workDensity.integrable hp
  have hc : Continuous (angleFlux p) := continuous_const.mul
    ((Real.continuous_rpow_const hp.le).mul angleCut.smooth.continuous)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun _ hu => angleFlux.hasDerivAt p hu.1) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, (powerDensity.angleDensity hp).mass,
    angleFlux, angleFlux, angleCut.upper (by norm_num : (3 / 4 : ℝ) ≤ 1),
    zero_rpow hp.ne'] at he
  linarith only [he]

/-- Pointwise angular domination with no use of a distribution function. -/
theorem workDensity.dominates (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) :
    0 ≤ workDensity p u ∧ powerDensity p u ≤ (1 - p)⁻¹ * workDensity p u := by
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (inv_pos.mpr (angleMass.positive hp)).le
    (mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hu p)
      (angleCut.antitone.deriv_nonpos (x := u)))
  have hle : (1 - p) * powerDensity p u ≤ workDensity p u := by
    unfold workDensity
    linarith only [hterm]
  exact ⟨(mul_nonneg (sub_nonneg.mpr hp'.le) (powerDensity.nonneg hp hu)).trans hle,
    (le_inv_mul_iff₀ (sub_pos.mpr hp')).mpr hle⟩

theorem workDensity.ae_dominates (hp : 0 < p) (hp' : p < 1) :
    ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ workDensity p u ∧ powerDensity p u ≤ (1 - p)⁻¹ * workDensity p u :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ hu => workDensity.dominates hp hp' hu.1

end UniqueCFT.Selection
end
