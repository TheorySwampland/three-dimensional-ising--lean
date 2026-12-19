module

public import StressTensor.Conservation.Inversion.Pullback
public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! Clearing the radial power in the divergence of a tensor pairing.
Only values on a neighborhood of the evaluation point are needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.Conservation.Inversion
open scoped Topology

private theorem density_slope (d : ℝ) {x : Point 2} (hx : x ≠ 0)
    (i : Fin 3) {f : Point 2 → ℝ} (hf : DifferentiableAt ℝ f x) :
    Conservation.Inversion.slope x i (fun z => sqLength z ^ (d - 3) * f z) =
      sqLength x ^ (d - 3 - 1) *
        (sqLength x * Conservation.Inversion.slope x i f - (2 * (3 - d)) * (x i * f x)) := by
  have hp := (sqLength_pos hx).ne'
  have hw := (differentiable_sq x).hasFDerivAt.rpow_const (p := d - 3) (Or.inl hp)
  have he : sqLength x ^ (d - 3) = sqLength x ^ (d - 3 - 1) * sqLength x := by
    rw [Real.rpow_sub_one hp, div_mul_cancel₀ _ hp]
  rw [slope_product i hw.differentiableAt hf, he]
  unfold Conservation.Inversion.slope
  rw [hw.fderiv, smul_apply, smul_eq_mul, derivative_sq]
  change _ * (2 * (x ⬝ᵥ axis i)) * _ + _ = _
  rw [dot_axis]
  ring

/-- Remove the weight from a conserved pairing, replacing it locally
by any differentiable formula for the unweighted entries. -/
theorem density_equation {d : ℝ} {x : Point 2} {f g : Components}
    (hx : x ≠ 0) (j : Fin 3) (hg : ∀ i, DifferentiableAt ℝ (g i j) x)
    (he : ∀ i, f i j =ᶠ[𝓝 x] g i j)
    (hd : divergence (fun i k z => sqLength z ^ (d - 3) * f i k z) x j = 0) :
    sqLength x * divergence g x j = (2 * (3 - d)) * ∑ i, x i * g i j x := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos (sqLength_pos hx) (d - 3 - 1)).ne'
  rw [mul_zero]
  refine Eq.trans ?_ hd
  unfold divergence
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← density_slope d hx i (hg i)]
  have h : (fun z => sqLength z ^ (d - 3) * f i j z) =ᶠ[𝓝 x]
      (fun z => sqLength z ^ (d - 3) * g i j z) :=
    (EventuallyEq.refl _ _).mul (he i)
  exact (DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) _).symm

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
