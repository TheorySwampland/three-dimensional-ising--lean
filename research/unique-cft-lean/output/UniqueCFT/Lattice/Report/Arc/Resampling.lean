module

public import UniqueCFT.Lattice.Report.Arc.Normalizer

/-! Projection and differentiation of finite-box spin resampling.
The derivative is a centered energy, including the dependence of the
normalizing factor itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y]

open Null.Resampling

theorem coefficient_apply {E : Type} [AddCommGroup E] [Module ℝ E]
    (l : B →ₗ[ℝ] ℝ) (v : A →ₗ[ℝ] B) (q : A ⊗[ℝ] E) :
    coefficient l (v.rTensor E q) = coefficient (l.comp v) q := by
  induction q using TensorProduct.inductionOn with
  | tmul x y => simp
  | add q r hq hr => simp only [map_add,hq,hr]

variable (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (w : Weight)
    (a : Y) (q : A ⊗[ℝ] Space Y) (k : ℕ) (x : Site → Y) (z : Word Y k)

theorem realPart_project :
    realPart c (π.toLinearMap.rTensor _ q) = realPart b q := by
  have he : c.residue.toLinearMap.comp π.toLinearMap = b.residue.toLinearMap :=
    LinearMap.ext (residue_project b c π)
  rw [Resampling.realPart,coefficient_apply,he]
  rfl

theorem energy_tensor (l : A →ₗ[ℝ] B) :
    l (energy w a q k x z) = energy w a (l.rTensor _ q) k x z := by
  induction q using TensorProduct.inductionOn with
  | tmul u v => simp [energy]
  | add q r hq hr => simp only [energy,map_add] at hq hr ⊢; rw [hq,hr]

theorem delta_project :
    π (delta b w a q k x z) = delta c w a (π.toLinearMap.rTensor _ q) k x z := by
  rw [delta,delta,map_sub,AlgHom.commutes,realPart_project b c π]
  exact congrArg (· - _) (energy_tensor w a q k x z π.toLinearMap)

theorem p_project :
    p c w a (π.toLinearMap.rTensor _ q) k x z = p b w a q k x z := by
  rw [p,p,realPart_project b c π]

theorem exponential_project :
    π (exponential b w a q k x z) = exponential c w a (π.toLinearMap.rTensor _ q) k x z := by
  have h := finiteExp_project b c π (residue_delta b w a q k x z)
  rw [delta_project] at h
  exact h

theorem normalizer_project :
    π (normalizer b w a q k x) = normalizer c w a (π.toLinearMap.rTensor _ q) k x := by
  simp only [normalizer,map_sum,map_smul,exponential_project b c π,p_project b c π]

theorem mass_project :
    π (mass b w a q k x z) = mass c w a (π.toLinearMap.rTensor _ q) k x z := by
  have hr := project_inverse π (reciprocal_mul b w a q k x)
    (reciprocal_mul c w a (π.toLinearMap.rTensor _ q) k x)
    (normalizer_project b c π w a q k x)
  rw [mass,mass,correction,correction,map_smul,map_mul,hr,
    exponential_project b c π,p_project b c π]

namespace Differential

variable (D : Differential A B)

theorem dot_exponential :
    D.dot (exponential b w a q k x z) =
    D.project (exponential b w a q k x z) * energy w a (D.dot.rTensor _ q) k x z := by
  have h := D.dot_finiteExp (zero_power b (residue_delta b w a q k x z))
  have he : D.dot (delta b w a q k x z) = energy w a (D.dot.rTensor _ q) k x z := by
    rw [delta,map_sub,D.dot_real,sub_zero,energy_tensor]
  rw [he] at h
  exact h

theorem dot_mass :
    D.dot (mass b w a q k x z) = D.project (mass b w a q k x z) *
      (energy w a (D.dot.rTensor _ q) k x z - ∑ v,
        D.project (mass b w a q k x v) * energy w a (D.dot.rTensor _ q) k x v) := by
  let W := fun v => p b w a q k x v • exponential b w a q k x v
  have hm (v) : mass b w a q k x v = reciprocal b w a q k x * W v :=
    (mul_smul_comm _ _ _).symm
  simp only [hm]
  refine D.dot_normalized (w := W) (reciprocal_mul b w a q k x)
    (energy w a (D.dot.rTensor _ q) k x) ?_ z
  intro v
  unfold W
  rw [map_smul,map_smul,D.dot_exponential,smul_mul_assoc]

end Differential

end UniqueCFT.Report.Arc
end
