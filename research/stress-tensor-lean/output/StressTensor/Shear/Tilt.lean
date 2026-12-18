module

public import StressTensor.Shear.Diagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! One reflection exchanges the coordinate and diagonal frames, preserving
the Euclidean ball and its exterior. It acts before any projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open MeasureTheory Filter UniqueCFT.Radial QFTInfra.Foundation
open UniqueCFT (sqLength sqLength_smul)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def tilt : Point 2 := axis 0 - (Real.sqrt 2 / 2) • (axis 0 + axis 1)

theorem tilt_first :
    (mirror tilt).motion (axis 0) = (Real.sqrt 2 / 2) • (axis 0 + axis 1) := by
  apply mirror_compare
  rw [axis_sqLength,sqLength_smul,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num [sqLength,dotProduct,Fin.sum_univ_succ,axis,Pi.single_apply]

theorem tilt_second :
    (mirror tilt).motion (axis 1) = (Real.sqrt 2 / 2) • (axis 0 - axis 1) := by
  have he : axis 1 - (Real.sqrt 2/2) • (axis 0 - axis 1) = -(1+Real.sqrt 2) • tilt := by
    funext i
    fin_cases i <;>
      norm_num [tilt,axis,Pi.single_apply] <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hz : -(1+Real.sqrt 2) ≠ 0 := by exact neg_ne_zero.mpr (by positivity)
  rw [← mirror_normal_smul tilt hz,← he]
  apply mirror_compare
  rw [axis_sqLength,sqLength_smul,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num [sqLength,dotProduct,Fin.sum_univ_succ,axis,Pi.single_apply]

theorem tilt_third : (mirror tilt).motion (axis 2) = axis 2 := by
  rw [mirror_apply,axis_dot]
  simp [tilt,axis]

theorem tilt_swap :
    (mirror tilt).motion (axis 1 - axis 0) = (-Real.sqrt 2) • axis 1 := by
  rw [mirror_sub,tilt_first,tilt_second]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem reflect_spin (y : Point 2) (F : Ambient μ) :
    spinLp hμ (reflectLp hμ y F) = reflectLp hμ y (spinLp hμ F) := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (reflectLp_ae hμ y F))).trans ?_
  refine EventuallyEq.trans ?_ ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp (spinLp_ae hμ F))).symm
  exact Eventually.of_forall fun ω => congrArg F
    (show (mirror y).sample (-ω) = -(mirror y).sample ω by ext; rfl)

theorem reflect_smul_normal (u : Point 2) {b : ℝ} (hb : b ≠ 0) (F : Ambient μ) :
    reflectLp hμ (b • u) F = reflectLp hμ u F :=
  congrArg (fun z : UniqueCFT.Coupling.Rigid =>
    Lp.compMeasurePreserving z.sample (z.preserving hμ) F) (mirror_normal_smul u hb)

theorem reflect_conj (y u : Point 2) (F : Ambient μ) :
    reflectLp hμ y (reflectLp hμ u (reflectLp hμ y F)) =
      reflectLp hμ ((mirror y).motion u) F :=
  reflectLp_triple hμ (mirror_conjugate y u) F

variable {hμ} {F : Ambient μ}

theorem LocalDiagonal.tilted (h : LocalDiagonal hμ F) :
    LocalSector hμ (reflectLp hμ tilt F) := by
  have hp : Real.sqrt 2 / 2 ≠ 0 := by positivity
  constructor
  · rw [reflect_spin,h.even]
  · apply (reflectLp hμ tilt).injective
    rw [reflect_conj,tilt_first,reflect_smul_normal _ _ hp,h.first,map_neg,reflectLp_twice]
  · apply (reflectLp hμ tilt).injective
    rw [reflect_conj,tilt_second,reflect_smul_normal _ _ hp,h.second,map_neg,reflectLp_twice]
  · apply (reflectLp hμ tilt).injective
    rw [reflect_conj,tilt_third,h.third,reflectLp_twice]
  · apply (reflectLp hμ tilt).injective
    rw [reflect_conj,tilt_swap,reflect_smul_normal _ _ (neg_ne_zero.mpr (by positivity)),
      h.swap,reflectLp_twice]

end StressTensor.Shear
end
