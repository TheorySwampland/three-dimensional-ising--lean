module

public import StressTensor.Affine.Mass
public import StressTensor.Affine.Locality.Crop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two truncations at a common center are compared in one and the
same enclosing box. The single-crop moment estimate already controls
every pair of cutoff radii needed by the two-scale projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (CropMoment outerBox innerBox cropped anchored affineIncrement)
open StressTensor.Affine.Locality (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate_zero)

theorem tail_of_crop {ν : CriticalState} {A : Tensor} (hc : CropMoment ν A) : Tail ν A := by
  intro N
  obtain ⟨B,hb,he⟩ := hc N
  refine ⟨B+B,add_nonneg hb hb,?_⟩
  filter_upwards [he] with s hs ho M M' hm hy
  let R := (s:ℝ) * M' * 16
  have hr : (s:ℝ)*M' = R/16 := by unfold R; ring
  have hx : (0 : Site) ∈ innerBox R := by
    apply mem_box_iff_latticeRadius_le.mpr
    rw [latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _
  have hu := hs ho R M hm
    ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans_eq hr) 0 hx
  have hv := hs ho R M' (hm.trans hy) hr.le 0 hx
  have hd := hu.sub hv
  refine (hd.congr (g := fun σ => affineIncrement ν s M' A σ -
    affineIncrement ν s M A σ) ?_).mono ?_
  · refine Eventually.of_forall fun σ => ?_
    simp only [cropped, translate_zero, sub_sub_sub_cancel_left]
    rfl
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith only [hm]) hy
      (neg_nonpos.mpr (Nat.cast_nonneg _))) hb)

end StressTensor.Unit
end
