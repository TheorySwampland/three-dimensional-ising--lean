module

public import StressTensor.Lower.Pair
public import UniqueCFT.Conformal.DistributionMoment
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Strict positivity of the first-point translation derivative of the
magnetic two-point kernel on an ordered pair of windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

abbrev Position := Config 2 2

def tangent : Position := ![axis, 0]

/-- The coefficient remains explicit to allow both unit two-point and
variance-normalized kernels. -/
def PairPower (K : CorrelationKernel) (Δ b : ℝ) : Prop :=
  ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = radius (x - y) ^ (-2 * Δ) * b

variable {Δ b R : ℝ} {K : CorrelationKernel} {p : Position} {f g : RealTest}

theorem ordered_injective (h : p 0 0 < p 1 0) : Function.Injective p := by
  have hn : p 0 ≠ p 1 := fun e => h.ne (congrFun e 0)
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hn he).elim
  · exact (hn he.symm).elim
  · rfl

theorem PairPower.near (hK : PairPower K Δ b) (h : p 0 0 < p 1 0) :
    K 2 =ᶠ[𝓝 p] fun q => radius (q 0 - q 1) ^ (-2 * Δ) * b := by
  have hh : ∀ᶠ q : Position in 𝓝 p, q 0 0 < q 1 0 :=
    ((continuous_apply 0).comp (continuous_apply (0 : Fin 2))).continuousAt.eventually_lt
      ((continuous_apply 0).comp (continuous_apply (1 : Fin 2))).continuousAt h
  filter_upwards [hh] with q hq
  have e : q = ![q 0, q 1] := by funext i; fin_cases i <;> rfl
  exact (congrArg (K 2) e).trans (hK _ _ ((ordered_injective hq).ne (by decide)))

private theorem radial_smooth (h : p 0 0 < p 1 0) :
    ContDiffAt ℝ ∞ (fun q : Position => radius (q 0 - q 1)) p := by
  have hn : p 0 ≠ p 1 := (ordered_injective h).ne (by decide)
  have hr : ContDiffAt ℝ ∞ radius (p 0 - p 1) := by
    simpa only [sub_zero] using contDiffAt_radius_sub (sub_ne_zero.mpr hn)
  have hd : ContDiffAt ℝ ∞ (fun q : Position => q 0 - q 1) p := by fun_prop
  have hi := hr.comp p hd
  exact hi

private theorem radial_shift (h : p 0 0 < p 1 0) :
    fderiv ℝ (fun q : Position => radius (q 0 - q 1)) p tangent =
      (p 0 0 - p 1 0) / radius (p 0 - p 1) := by
  have hn : p 0 ≠ p 1 := (ordered_injective h).ne (by decide)
  have hr : ContDiffAt ℝ ∞ radius (p 0 - p 1) := by
    simpa only [sub_zero] using contDiffAt_radius_sub (sub_ne_zero.mpr hn)
  have hd := (hr.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).fun_sub (hasFDerivAt_apply 1 p))
  change fderiv ℝ (radius ∘ (fun q : Position => q 0 - q 1)) p tangent = _
  rw [hd.fderiv]
  change fderiv ℝ radius (p 0 - p 1) (axis - 0) = _
  simpa only [axis, Pi.sub_apply, Pi.zero_apply, sub_zero] using
    partial_radius_sub (sub_ne_zero.mpr hn) 0

theorem PairPower.smooth (hk : PairPower K Δ b) (h : p 0 0 < p 1 0) :
    ContDiffAt ℝ ∞ (K 2) p := by
  have hp := radius_sub_pos ((ordered_injective h).ne (by decide : (0 : Fin 2) ≠ 1))
  exact (((radial_smooth h).rpow_const_of_ne (p := -2 * Δ) hp.ne').mul
    (contDiffAt_const (c := b))).congr_of_eventuallyEq (hk.near h)

theorem PairPower.translation (hk : PairPower K Δ b) (h : p 0 0 < p 1 0) :
    fderiv ℝ (K 2) p tangent =
      (-2 * Δ * radius (p 0 - p 1) ^ (-2 * Δ - 1)) *
        ((p 0 0 - p 1 0) / radius (p 0 - p 1)) * b := by
  have hp := radius_sub_pos ((ordered_injective h).ne (by decide : (0 : Fin 2) ≠ 1))
  have hd := ((radial_smooth h).differentiableAt (by simp)).hasFDerivAt
  have he := (hd.rpow_const (p := -2 * Δ) (Or.inl hp.ne')).mul_const b
  rw [(hk.near h).fderiv_eq, he.fderiv]
  simp only [smul_apply, smul_eq_mul, radial_shift h]
  ring

theorem PairPower.translation_pos (hk : PairPower K Δ b) (hd : 0 < Δ) (hb : 0 < b)
    (h : p 0 0 < p 1 0) : 0 < fderiv ℝ (K 2) p tangent := by
  have hp := radius_sub_pos ((ordered_injective h).ne (by decide : (0 : Fin 2) ≠ 1))
  rw [hk.translation h]
  exact mul_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hd) (Real.rpow_pos_of_pos hp _))
    (div_neg_of_neg_of_pos (sub_neg.mpr h) hp)) hb

/-- The product rule differentiates just the first insertion. -/
theorem product_shift (f g : RealTest) (p : Position) :
    wardProduct ![-partialTest 0 f, g] p = -fderiv ℝ (wardProduct ![f, g]) p tangent := by
  have h₀ : HasFDerivAt (fun q : Position => f (q 0))
      ((fderiv ℝ f (p 0)).comp (ContinuousLinearMap.proj 0)) p :=
    f.differentiable.differentiableAt.hasFDerivAt.comp p (hasFDerivAt_apply 0 p)
  have h₁ : HasFDerivAt (fun q : Position => g (q 1))
      ((fderiv ℝ g (p 1)).comp (ContinuousLinearMap.proj 1)) p :=
    g.differentiable.differentiableAt.hasFDerivAt.comp p (hasFDerivAt_apply 1 p)
  have hd := h₀.fun_mul h₁
  have he : wardProduct ![f, g] = fun q : Position => f (q 0) * g (q 1) := by
    funext q
    simp [wardProduct, Fin.prod_univ_two]
  rw [he]
  simp only [wardProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_apply, Ward.partial_apply, hd.fderiv, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, tangent, axis, map_zero]
  ring

theorem Pair.ordered_product (h : Pair R f g) (p : Position)
    (hp : p ∈ tsupport (wardProduct ![f, g])) : p 0 0 < p 1 0 :=
  h.ordered (tsupport_wardProduct _ hp 0) (tsupport_wardProduct _ hp 1)

end StressTensor.Lower
end
