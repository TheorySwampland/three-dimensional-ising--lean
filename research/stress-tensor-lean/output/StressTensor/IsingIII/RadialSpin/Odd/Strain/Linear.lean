module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Proportional
public import StressTensor.IsingIII.WardCharge.Basic
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity
import StressTensor.Ward.Test
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-! A symmetric polarization reads the symmetrized cutoff strain
as a full sum of first moments. The two halves contribute equally. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open DilationCharge (strainWindow)

theorem linear_strain (L : Tensor →ₗ[ℝ] ℝ) (hL : ∀ A, L A.transpose = L A)
    (χ : RealTest) (x : Point 2) :
    L (strainWindow χ 0 x) = ∑ j, ∑ i, L (Matrix.single i j 1) * (x j * partialTest i χ x) := by
  let M : Tensor := Matrix.of fun i j => x j * partialTest i χ x
  have he : strainWindow χ 0 x = (1/2 : ℝ) • (M + M.transpose) := by
    ext i j
    simp only [strainWindow, M, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Pi.zero_apply, sub_zero, smul_eq_mul]
    ring
  have hm : L (strainWindow χ 0 x) = L M := by
    rw [he, map_smul, map_add, hL, smul_eq_mul]
    ring
  rw [hm, Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : Matrix.single i j (M i j) = M i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {W : Tensor →ₗ[ℝ] Space μ} {χ : RealTest}

theorem bind_strain (hW : Multiplet hμ hs W) (s : ℝ) (F G : Ambient μ)
    (χ : RealTest) (x : Point 2) :
    bind (insertAt hμ hs 3 (W (strainWindow χ 0 x)) x s) F G =
      ∑ j, ∑ i, bind (insertAt hμ hs 3 (entries W i j) x s) F G * (x j * partialTest i χ x) := by
  let L : Tensor →ₗ[ℝ] ℝ := {
    toFun A := bind (insertAt hμ hs 3 (W A) x s) F G
    map_add' A B := by
      have he : insertAt hμ hs 3 (W (A+B)) x s =
          insertAt hμ hs 3 (W A) x s + insertAt hμ hs 3 (W B) x s := by
        rw [map_add, insertAt, insertAt, insertAt, Submodule.coe_add, map_add, smul_add]
      rw [he, bind_add_left (insert_bounded hμ hs (hW.mode A) x s)
        (insert_bounded hμ hs (hW.mode B) x s)]
    map_smul' c A := by
      have he : insertAt hμ hs 3 (W (c • A)) x s = c • insertAt hμ hs 3 (W A) x s := by
        rw [map_smul, insertAt, insertAt, Submodule.coe_smul_of_tower, map_smul, smul_comm]
      rw [he, bind_smul_left (insert_bounded hμ hs (hW.mode A) x s), RingHom.id_apply,
        smul_eq_mul]
  }
  exact linear_strain L (fun A => congrArg (fun v => bind (insertAt hμ hs 3 v x s) F G)
    (hW.symmetric A)) χ x

/-- Combine the nine coordinate integrals before testing the separated
kernel. Compact support is required only for the cutoff. -/
theorem dilation_strain (hW : Multiplet hμ hs W)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (s : ℝ) (F G : Ambient μ) :
    dilation hμ hs (entries W) s χ F G =
      ∫ x, bind (insertAt hμ hs 3 (W (strainWindow χ 0 x)) x s) F G := by
  have hi (i j : Fin 3) : Integrable (fun x : Point 2 =>
      bind (insertAt hμ hs 3 (entries W i j) x s) F G * (x j * partialTest i χ x)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (bind_insert_continuous hμ hs (hW.mode (Matrix.single i j 1)) s F G).mul
        ((continuous_apply j).mul (partialTest i χ).continuous)
    · exact (Ward.partial_compact i hc).mul_left.mul_left
  simp_rw [bind_strain hW s F G χ]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => hi i j]
  rfl

end StressTensor.IsingIII.RadialSpin.Odd
