module

public import StressTensor.Measurement.Triple.Window
public import StressTensor.ThreePoint.Basic
import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The three-point law alone gives smoothness on separated triples.
Its use for calibration does not require regularity of higher stress moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {K : MixedKernel} {Δ c : ℝ} {p : TriplePosition}

private theorem radius_smooth {x : Point 2} (hx : x ≠ 0) : ContDiffAt ℝ ∞ radius x := by
  have h : ContDiffAt ℝ ∞ (fun y : Point 2 => ∑ d, y d ^ 2) x := by fun_prop
  have hne : ∑ d, x d ^ 2 ≠ 0 := by
    intro hz
    have hh := radius_pos_of_ne x hx
    rw [radius, hz, Real.sqrt_zero] at hh
    exact lt_irrefl 0 hh
  exact h.sqrt hne

private theorem triple_ne (h : IsSeparated ![p.1] p.2) :
    p.1 ≠ p.2 0 ∧ p.1 ≠ p.2 1 ∧ p.2 0 ≠ p.2 1 := by
  obtain ⟨_, hxy, hux⟩ := separated_iff.mp h
  exact ⟨hux 0 0, hux 0 1, hxy.ne (by decide)⟩

private theorem shape_smooth (h : IsSeparated ![p.1] p.2) (A : Tensor) :
    ContDiffAt ℝ ∞
      (fun q : TriplePosition => contract A (threePointTensor q.1 (q.2 0) (q.2 1))) p := by
  obtain ⟨hx, hy, hxy⟩ := triple_ne h
  let V := fun q : TriplePosition =>
    Kelvin.inv (q.2 0 - q.1) - Kelvin.inv (q.2 1 - q.1)
  have hd : V p ≠ 0 :=
    sub_ne_zero.mpr (Kelvin.inv_bijective.1.ne (fun he => hxy (sub_left_inj.mp he)))
  have hv : ContDiffAt ℝ ∞ V p := by
    have h₀ : ContDiffAt ℝ ∞ (fun q : TriplePosition => q.2 0 - q.1) p := by fun_prop
    have h₁ : ContDiffAt ℝ ∞ (fun q : TriplePosition => q.2 1 - q.1) p := by fun_prop
    exact ((Kelvin.inv_smooth (sub_ne_zero.mpr hx.symm)).comp p h₀).sub
      ((Kelvin.inv_smooth (sub_ne_zero.mpr hy.symm)).comp p h₁)
  have hr : ContDiffAt ℝ ∞ (fun q => (radius (V q) ^ 2)⁻¹) p :=
    (((radius_smooth hd).comp p hv).pow 2).inv (pow_ne_zero _ (radius_pos_of_ne _ hd).ne')
  change ContDiffAt ℝ ∞ (fun q => contract A
    ((radius (V q) ^ 2)⁻¹ • Matrix.vecMulVec (V q) (V q) - (1 / 3 : ℝ) • (1 : Tensor))) p
  simp only [contract, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact contDiffAt_const.mul
    ((hr.mul ((contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv j))).sub contDiffAt_const)

/-- Smoothness of the mixed stress-spin-spin kernel in all three variables,
for any constant prefactor and any matrix polarization. -/
theorem three_point_smooth (h3 : ThreePoint.HasThreePoint Δ K c) (A : Tensor)
    (h : IsSeparated ![p.1] p.2) : ContDiffAt ℝ ∞ (probeSignal K A) p := by
  obtain ⟨hx, hy, hxy⟩ := triple_ne h
  have hr (f : TriplePosition → Point 2) (hf : ContDiffAt ℝ ∞ f p) (hn : f p ≠ 0) :
      ContDiffAt ℝ ∞ (fun q => radius (f q)) p := (radius_smooth hn).comp p hf
  have hx' := hr (fun q => q.1 - q.2 0) (by fun_prop) (sub_ne_zero.mpr hx)
  have hy' := hr (fun q => q.1 - q.2 1) (by fun_prop) (sub_ne_zero.mpr hy)
  have hxy' := hr (fun q => q.2 0 - q.2 1) (by fun_prop) (sub_ne_zero.mpr hxy)
  have hn := (radius_pos_of_ne _ (sub_ne_zero.mpr hxy)).ne'
  have hw := (hxy'.rpow_const_of_ne (p := 3 - 2 * Δ) hn).div ((hx'.pow 3).mul (hy'.pow 3))
    (mul_ne_zero (pow_ne_zero _ (radius_pos_of_ne _ (sub_ne_zero.mpr hx)).ne')
      (pow_ne_zero _ (radius_pos_of_ne _ (sub_ne_zero.mpr hy)).ne'))
  apply (((contDiffAt_const (c := c)).mul hw).mul (shape_smooth h A)).congr_of_eventuallyEq
  filter_upwards [nearby_separated h] with q hq
  obtain ⟨h₁, h₂, h₃⟩ := triple_ne hq
  have he : q.2 = ![q.2 0, q.2 1] := by funext i; fin_cases i <;> rfl
  unfold probeSignal
  exact (congrArg (fun y => K 1 2 ![q.1] y ![A]) he).trans (h3 _ _ _ h₁ h₂ h₃ A)

theorem signal_continuous_of_three_point (h3 : HasMagneticThreePoint Δ K) (A : Tensor)
    (h : IsSeparated ![p.1] p.2) : ContinuousAt (probeSignal K A) p :=
  (three_point_smooth ((ThreePoint.normalized_iff Δ K).mp h3) A h).continuousAt

end StressTensor.Measurement
end
