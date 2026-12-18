module

public import StressTensor.Charge.Window.Bump
public import StressTensor.Ward.Test
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Differentiating the compactly cut off dilation. The scalar part of its
strain is removed *before* invoking the separated insertion formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge.Window

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

variable {χ : ℝ → ℝ} {t : ℝ} {v : Fin 3 → RealTest}

theorem exists_velocity (hs : ContDiff ℝ ∞ χ) (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0)
    (ht : 0 < t) : ∃ v : Fin 3 → RealTest, IsCompactFamily v ∧
      ∀ i x, v i x = x i * cutoff χ t x := by
  let g (i : Fin 3) (x : Point 2) := x i * cutoff χ t x
  have hc (i : Fin 3) : HasCompactSupport (g i) := (cutoff_compact ho ht).mul_left
  have hd (i : Fin 3) : ContDiff ℝ ∞ (g i) := (contDiff_apply ℝ _ i).mul (cutoff_smooth hs t)
  exact ⟨fun i => (hc i).toSchwartzMap (hd i), fun i => hc i, fun i x => rfl⟩

/-- A factor of length in a vector field cancels the chain-rule factor. -/
theorem fderiv_dilate {g h : Point 2 → ℝ} (ht : 0 < t)
    (he : ∀ x, g (t • x) = t * h x) (x : Point 2) :
    fderiv ℝ g (t • x) = fderiv ℝ h x := by
  have he' : (fun y => g (t • y)) = t • h := funext he
  have hd := fderiv_comp_smul (f := g) (x := x) t
  rw [he', fderiv_const_smul_field, Pi.smul_apply] at hd
  exact smul_right_injective (Point 2 →L[ℝ] ℝ) ht.ne' hd.symm

theorem radial_partial (hs : ContDiff ℝ ∞ χ) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (fun y => χ (radius y ^ 2)) x (Pi.single i 1) =
      deriv χ (radius x ^ 2) * (2 * x i) := by
  have h : fderiv ℝ (fun y => radius y ^ 2) x (Pi.single i 1) = 2 * x i := by
    simp only [radius_square]
    simpa using UniqueCFT.partial_sq_dist x 0 i
  have hd := ((hs.differentiable (by simp) (radius x ^ 2)).hasDerivAt).comp_hasFDerivAt x
    ((radius_square_smooth.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (χ ∘ (fun y => radius y ^ 2)) _ _ = _
  rw [hd.fderiv, smul_apply, smul_eq_mul, h, mul_comm]

theorem velocity_partial (hs : ContDiff ℝ ∞ χ) (ht : 0 < t)
    (hv : ∀ i x, v i x = x i * cutoff χ t x) (x : Point 2) (i j : Fin 3) :
    partialTest i (v j) (t • x) =
      (2 * deriv χ (radius x ^ 2)) * (x i * x j) +
        χ (radius x ^ 2) * ((Pi.single i 1 : Point 2) j) := by
  let g (y : Point 2) := y j * χ (radius y ^ 2)
  have he (y : Point 2) : v j (t • y) = t * g y := by
    rw [hv, cutoff, inv_smul_smul₀ ht.ne', Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [Ward.partial_apply, fderiv_dilate ht he]
  have hc : DifferentiableAt ℝ (fun y => χ (radius y ^ 2)) x :=
    (hs.comp radius_square_smooth).differentiable (by simp) x
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) j x).fun_mul hc.hasFDerivAt
  unfold g
  rw [hd.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, radial_partial hs]
  ring

theorem strain_scaled (hs : ContDiff ℝ ∞ χ) (ht : 0 < t)
    (hv : ∀ i x, v i x = x i * cutoff χ t x) (u : Point 2) :
    strain v (t • u) = shell χ u + cutoff χ t (t • u) • (1 : Tensor) := by
  ext i j
  simp only [strain, Matrix.of_apply, velocity_partial hs ht hv, shell, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, cutoff, inv_smul_smul₀ ht.ne']
  by_cases h : i = j
  · subst j
    simp only [Pi.single_eq_same, Matrix.one_apply_eq]
    ring
  simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]
  ring

theorem subtract_scalar_test {H : Point 2 → Tensor} {ρ : Point 2 → ℝ}
    (hH : IsTensorTest H) (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ) :
    IsTensorTest (fun x => H x - ρ x • (1 : Tensor)) := by
  have hsc : HasCompactSupport (fun x => ρ x • (1 : Tensor)) :=
    hc.smul_right (f' := fun _ => (1 : Tensor))
  refine ⟨hH.1.sub hsc, fun x => ?_, fun i j => ?_⟩
  · show (H x - ρ x • (1 : Tensor)).transpose = _
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, (hH.2.1 x).eq]
  · exact (hH.2.2 i j).sub (hs.mul (contDiff_const (c := (1 : Tensor) i j)))

end StressTensor.Charge.Window
end
