module

public import UniqueCFT.Lattice.Report.Arc.Divergence
import Mathlib.Tactic.NormNum

/-! Translation and reflection on the finite algebra of readings.
Letter relabeling commutes with shifts, while inversion reverses them. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] {φ ψ : Y → Y}

theorem spin_shift (φ : Y → Y) (i : Site) (X : B ⊗[ℝ] ↥(localized Y)) :
    (tableSpin φ).baseChange B (shiftA B Y i X) =
      shiftA B Y i ((tableSpin φ).baseChange B X) := by
  induction X using TensorProduct.inductionOn with
  | tmul b f => rw [shift_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,shift_tmul]; rfl
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem invert_shift (ψ : Y → Y) (i : Site) (X : B ⊗[ℝ] ↥(localized Y)) :
    (tableInvert ψ).baseChange B (shiftA B Y i X) =
      shiftA B Y (-i) ((tableInvert ψ).baseChange B X) := by
  induction X using TensorProduct.inductionOn with
  | tmul b f =>
    rw [shift_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,shift_tmul]
    congr 1
    apply Subtype.ext
    funext x
    rw [tableInvert_apply,shiftMap_apply,shiftMap_apply,tableInvert_apply]
    refine congrArg f.val (funext fun j => ?_)
    simp [Projection.shift,add_comm]
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem spin_unit (φ : Y → Y) : (tableSpin φ).baseChange B (unit B Y) = unit B Y := by
  rw [unit,LinearMap.baseChange_tmul]
  rfl

theorem invert_unit (ψ : Y → Y) : (tableInvert ψ).baseChange B (unit B Y) = unit B Y := by
  rw [unit,LinearMap.baseChange_tmul]
  rfl

theorem spin_twice (hφ : Function.Involutive φ) (X : B ⊗[ℝ] ↥(localized Y)) :
    (tableSpin φ).baseChange B ((tableSpin φ).baseChange B X) = X := by
  induction X using TensorProduct.inductionOn with
  | tmul b f => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,tableSpin_twice hφ]
  | add X Y hx hy => rw [map_add,map_add,hx,hy]

theorem invert_twice (hψ : Function.Involutive ψ) (X : B ⊗[ℝ] ↥(localized Y)) :
    (tableInvert ψ).baseChange B ((tableInvert ψ).baseChange B X) = X := by
  induction X using TensorProduct.inductionOn with
  | tmul b f => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,tableInvert_twice hψ]
  | add X Y hx hy => rw [map_add,map_add,hx,hy]

theorem spin_invert (h : Function.Commute ψ φ) (X : B ⊗[ℝ] ↥(localized Y)) :
    (tableSpin φ).baseChange B ((tableInvert ψ).baseChange B X) =
      (tableInvert ψ).baseChange B ((tableSpin φ).baseChange B X) := by
  induction X using TensorProduct.inductionOn with
  | tmul b f => simp only [LinearMap.baseChange_tmul,tableSpin_invert h]
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

def half (B : Type) [CommRing B] [Algebra ℝ B] := algebraMap ℝ B (1/2)

theorem halve (X : B ⊗[ℝ] ↥(localized Y)) : half B • (X+X) = X := by
  have h : half B + half B = 1 := by
    rw [half,← map_add,show (1:ℝ)/2+1/2=1 by norm_num,map_one]
  rw [smul_add,← add_smul,h,one_smul]

end UniqueCFT.Report.Arc
end
