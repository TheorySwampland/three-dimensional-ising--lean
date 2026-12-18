module

public import StressTensor.Ward.Estimate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Local Lipschitz control of Taylor velocities on the actual lattice.
The scalar amplitude uses the companion order bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_cast)

def SlopeBound (n : ℕ) (C a : ℝ) (o : Site) (U : Variation) : Prop :=
  ∀ i j d, |U.1 i d - U.1 j d| ≤
    C * (max ‖offset a o i‖ ‖offset a o j‖)^n * latticeRadius (i-j)

variable {a : ℝ}

theorem offset_norm (ha : 0 < a) (o x : Site) :
    ‖offset a o x‖ = a * latticeRadius (x - o) := by
  rw [offset_eq, norm_smul, Real.norm_of_nonneg ha.le]
  exact congrArg (a * ·) (latticeRadius_cast _).symm

theorem offset_dist (ha : 0 < a) (o i j : Site) :
    ‖offset a o i - offset a o j‖ = a * latticeRadius (i - j) := by
  rw [show offset a o i - offset a o j = offset a j i by simp [offset], offset_norm ha]

theorem coefficient_diff (f : RealTest) (x u v : Point 2) :
    |coefficient f x u 2 - coefficient f x v 2| ≤
      SchwartzMap.seminorm ℝ 0 2 f * 2 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  have h := (iteratedFDeriv ℝ 2 f x).norm_image_sub_le (fun _ => u) (fun _ => v)
  have he : (fun _ : Fin 2 => u) - (fun _ => v) = (fun _ => u - v) := rfl
  simp only [Real.norm_eq_abs, Fintype.card_fin, Nat.cast_ofNat, he,
    pi_norm_const, Nat.reduceSub, pow_one] at h
  refine h.trans ?_
  gcongr
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 2 x

theorem quadratic_slope (ha : 0 < a) (w : ℝ) (v : Fin 3 → RealTest) (o : Site) :
    SlopeBound 1 (size v w 1) a o (quadratic a w v o) := by
  intro i j d
  simp only [quadratic, ← sub_div, abs_div, abs_of_pos ha, pow_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := coefficient_diff (v d) (latticePoint a o) (offset a o i) (offset a o j)
  rw [offset_dist ha] at h
  rw [div_le_iff₀ ha, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine h.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (size_component v w 1 d) (by norm_num))
    (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

end StressTensor.Ward.Quadratic
end
