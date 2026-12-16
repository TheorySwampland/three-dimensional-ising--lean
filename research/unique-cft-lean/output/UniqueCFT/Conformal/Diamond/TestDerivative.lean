module

public import UniqueCFT.Conformal.Diamond.RealTime

/-! Coordinate divergence in Lorentzian signature. Each diagonal
derivative is the time coordinate, giving the correction −3t when
the vector field is transposed onto compact tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTModel.Ising3D
open scoped ContDiff

/-- Compact smooth scalar test on spacetime. -/
def LocalTest (f : Point 2 → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- A first moment of a scalar test. -/
def weight (f : Point 2 → ℝ) (j : Fin 3) (x : Point 2) : ℝ := x j * f x

/-- Component of the flux of the test along the time Ward vector. -/
def flux (f : Point 2 → ℝ) (j : Fin 3) (x : Point 2) : ℝ := realTimeVector x j * f x

/-- Transpose of a constant translation derivative. -/
def shiftDerivative (f : Point 2 → ℝ) (v x : Point 2) : ℝ := -fderiv ℝ f x v

/-- Coordinate basis of spacetime. -/
def unit (j : Fin 3) : Point 2 := Pi.single j 1

theorem unit_expansion (x : Point 2) : ∑ j, x j • unit j = x := by
  funext i
  simp only [unit, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_apply]
  simp [Pi.single_apply]

theorem contDiff_realTimeVector : ContDiff ℝ ∞ realTimeVector := by
  unfold realTimeVector minkowski
  fun_prop

variable {f : Point 2 → ℝ}

theorem LocalTest.weight (hf : LocalTest f) (j : Fin 3) : LocalTest (weight f j) :=
  ⟨(contDiff_apply ℝ _ _).mul hf.1, hf.2.mul_left⟩

theorem LocalTest.flux (hf : LocalTest f) (j : Fin 3) : LocalTest (flux f j) :=
  ⟨((contDiff_apply ℝ _ j).comp contDiff_realTimeVector).mul hf.1, hf.2.mul_left⟩

theorem LocalTest.shiftDerivative (hf : LocalTest f) (v : Point 2) :
    LocalTest (shiftDerivative f v) :=
  ⟨((hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg,
    (hf.2.fderiv_apply ℝ v).neg⟩

theorem realTimeVector_diagonal (x : Point 2) (j : Fin 3) :
    fderiv ℝ (fun y => realTimeVector y j) x (unit j) = x 0 := by
  let γ := fun t : ℝ => x + t • unit j
  have hγ : HasDerivAt γ (unit j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (unit j)).const_add x
  have hx : γ 0 = x := by simp [γ]
  have hc := ((contDiff_apply ℝ _ j).comp contDiff_realTimeVector).differentiable
    (by simp) (γ 0)
  have hd := hc.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hx] at hd
  apply hd.unique
  have ht := hasDerivAt_id' (0 : ℝ)
  fin_cases j
  · have he : (fun y => realTimeVector y 0) ∘ (fun t : ℝ => x + t • unit 0) =
        fun t => ((x 0 + t)^2 + (x 1)^2 + (x 2)^2) / 2 := by
      funext t
      simp [realTimeVector_zero, unit]
    erw [he]
    apply (((((ht.const_add (x 0)).pow 2).add_const _).add_const _).div_const _).congr_deriv
    ring
  · have he : (fun y => realTimeVector y 1) ∘ (fun t : ℝ => x + t • unit 1) =
        fun t => x 0 * (x 1 + t) := by
      funext t
      simp [realTimeVector, time, unit]
    erw [he]
    simpa using (ht.const_add (x 1)).const_mul (x 0)
  · have he : (fun y => realTimeVector y 2) ∘ (fun t : ℝ => x + t • unit 2) =
        fun t => x 0 * (x 2 + t) := by
      funext t
      simp [realTimeVector, time, unit]
    erw [he]
    simpa using (ht.const_add (x 2)).const_mul (x 0)

/-- Expansion of the transposed conformal variation as a dilation
weight plus the three ordinary translation transposes. -/
theorem realTimeVariation_eq (Δ : ℝ) (f : RealTest) (x : Point 2) :
    realTimeVariation Δ f x =
      Δ * weight f 0 x + ∑ j, shiftDerivative (flux f j) (unit j) x := by
  have h (j : Fin 3) : shiftDerivative (flux f j) (unit j) x =
      -(realTimeVector x j * fderiv ℝ f x (unit j) + f x * x 0) := by
    have hc : DifferentiableAt ℝ (fun y => realTimeVector y j) x :=
      ((contDiff_apply ℝ _ j).comp contDiff_realTimeVector).differentiable (by simp) x
    unfold shiftDerivative flux
    erw [fderiv_mul hc (f.smooth'.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, realTimeVector_diagonal]
    rfl
  simp_rw [h]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht : ∑ j, realTimeVector x j * fderiv ℝ f x (unit j) =
      fderiv ℝ f x (realTimeVector x) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (fderiv ℝ f x) (unit_expansion (realTimeVector x))
  rw [ht, realTimeVariation, weight]
  push_cast
  ring

end UniqueCFT.Diamond
end
