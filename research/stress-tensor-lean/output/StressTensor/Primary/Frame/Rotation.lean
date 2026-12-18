module

public import StressTensor.Primary.Frame
public import UniqueCFT.Conformal.Radial.TurnAction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Conjugating a single axial reflection by two coordinate rotations gives
all nontrivial Householder maps. Both conjugations act on the same
radial realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Frame

open Real Matrix QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint (transform_comp transform_cancel transform_id reflection_rotate)

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    {i j : Fin 3}

def rotation (i j : Fin 3) (t : ℝ) : Tensor := householder (planeNormal i j t) * householder (axis j)

theorem rotation_orthogonal (i j : Fin 3) (t : ℝ) :
    (rotation i j t).transpose * rotation i j t = 1 := by
  rw [rotation,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (householder _) _,
    householder_orthogonal,one_mul,householder_orthogonal]

theorem rotation_apply (i j : Fin 3) (t : ℝ) (x : Point 2) :
    (rotation i j t).mulVec x = planeTurn i j t x := by
  rw [rotation,← mulVec_mulVec,planeTurn,mirror_motion,mirror_motion]

theorem turn_reflect (i j : Fin 3) (t : ℝ) (w : Point 2) (x : Space μ) :
    reflect hμ (planeTurn i j t w) (turn hμ i j t x) = turn hμ i j t (reflect hμ w x) := by
  simp only [turn_apply,planeTurn,← reflect_conjugate, reflect_twice]

theorem rotation_transform (i j : Fin 3) (t : ℝ) (w : Point 2) (A : Tensor) :
    transform (householder (planeTurn i j t w)) (transform (rotation i j t) A) =
      transform (rotation i j t) (transform (householder w) A) := by
  have H (x : Point 2) : householder x = inversionMatrix x := by
    rw [inversionMatrix, UniqueCFT.radius_sq, householder]
  rw [← rotation_apply, H, H, transform_comp, transform_comp,
    reflection_rotate (rotation_orthogonal i j t)]

/-- Resolve the azimuth of the last two components and then the polar
angle. Complex.arg at zero also covers a vector lying on the first axis. -/
theorem decompose (w : Point 2) (hw : w ≠ 0) :
    ∃ (a b r : ℝ), r ≠ 0 ∧ w = r • planeTurn 1 2 b (planeTurn 0 1 a (axis 0)) := by
  let z : ℂ := ⟨w 1,w 2⟩
  let u : ℂ := ⟨w 0,‖z‖⟩
  have he : w = ‖u‖ • planeTurn 1 2 (z.arg / 2) (planeTurn 0 1 (u.arg / 2) (axis 0)) := by
    funext k
    rw [Pi.smul_apply,smul_eq_mul]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    fin_cases k
    · change w 0 = _ * planeTurn 1 2 _ _ 0
      rw [planeTurn_other h01 h02,planeTurn_i h01,axis_self,axis_other h01,
        mul_zero,sub_zero,mul_one,mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_cos_arg]
    · change w 1 = _ * planeTurn 1 2 _ _ 1
      rw [planeTurn_i h12,planeTurn_other h02.symm h12.symm,axis_other h02,mul_zero,sub_zero,
        planeTurn_j h01,axis_self,axis_other h01,mul_zero,add_zero,mul_one,
        mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,mul_left_comm,
        Complex.norm_mul_sin_arg,mul_comm,show u.im = ‖z‖ from rfl,Complex.norm_mul_cos_arg]
    · change w 2 = _ * planeTurn 1 2 _ _ 2
      rw [planeTurn_j h12,planeTurn_other h02.symm h12.symm,axis_other h02,mul_zero,add_zero,
        planeTurn_j h01,axis_self,axis_other h01,mul_zero,add_zero,mul_one,
        mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,mul_left_comm,
        Complex.norm_mul_sin_arg,mul_comm,show u.im = ‖z‖ from rfl,Complex.norm_mul_sin_arg]
  exact ⟨_,_,_,fun hz => hw (he.trans (by rw [hz,zero_smul])),he⟩

def Reflects (S : Tensor → Space μ) (w : Point 2) : Prop :=
  ∀ A, S (transform (householder w) A) = reflect hμ w (S A)

theorem Reflects.turn {S : Tensor → Space μ} {w : Point 2} (h : Reflects hμ S w)
    {t : ℝ} (ht : ∀ A, S (transform (rotation i j t) A) = UniqueCFT.Radial.turn hμ i j t (S A)) :
    Reflects hμ S (planeTurn i j t w) := by
  intro A
  let Q := rotation i j t
  let B := transform Q.transpose A
  have he : A = transform (rotation i j t) B := by
    change A = transform Q (transform Q.transpose A)
    rw [transform_comp,mul_eq_one_symm (rotation_orthogonal i j t),transform_id]
  rw [he,rotation_transform,ht,ht,h,turn_reflect]

theorem reflects_all (S : Tensor → Space μ) (h : Reflects hμ S (axis 0))
    (ht : ∀ i j : Fin 3, i < j → ∀ t A, S (transform (rotation i j t) A) = turn hμ i j t (S A))
    (w : Point 2) : Reflects hμ S w := by
  by_cases hw : w = 0
  · subst w
    intro A
    have h₀ : householder 0 = 1 := by simp [householder,UniqueCFT.sqLength]
    rw [h₀,transform_id,reflect_origin]
  obtain ⟨a,b,r,hr,rfl⟩ := decompose w hw
  have hh := (h.turn hμ (ht 0 1 (by decide) a)).turn hμ (ht 1 2 (by decide) b)
  intro A
  have hm (u : Point 2) : householder (r • u) = householder u :=
    congrArg UniqueCFT.Coupling.Rigid.Q (mirror_normal_smul u hr)
  rw [hm,reflect_normal_smul hμ _ hr,hh]

end StressTensor.Primary.Frame
end
