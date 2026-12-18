module

public import StressTensor.Primary.Span
public import UniqueCFT.Conformal.Radial.Cubic

/-! Every ordered orthonormal pair is reached from a fixed face diagonal
frame by two Householder maps. The zero normal acts as the identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Frame

open Matrix QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq sqLength sqLength_smul)

variable {a b e f : Point 2}

def plus : Point 2 := (Real.sqrt 2 / 2) • (axis 0 + axis 1)

def minus : Point 2 := (Real.sqrt 2 / 2) • (axis 0 - axis 1)

theorem plus_radius : radius plus = 1 := by
  apply (sq_eq_sq₀ (show 0 ≤ radius plus from Real.sqrt_nonneg _) zero_le_one).mp
  rw [radius_sq, plus, sqLength_smul, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num [sqLength, dotProduct, Fin.sum_univ_succ, axis, Pi.single_apply]

theorem minus_radius : radius minus = 1 := by
  apply (sq_eq_sq₀ (show 0 ≤ radius minus from Real.sqrt_nonneg _) zero_le_one).mp
  rw [radius_sq, minus, sqLength_smul, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num [sqLength, dotProduct, Fin.sum_univ_succ, axis, Pi.single_apply]

theorem plus_dot_minus : plus ⬝ᵥ minus = 0 := by
  norm_num [plus, minus, smul_dotProduct, dotProduct_smul, dotProduct,
    Fin.sum_univ_succ, axis, Pi.single_apply]

theorem shear_eq :
    shear plus minus = Matrix.single 0 1 1 + Matrix.single 1 0 1 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shear,plus,minus,vecMulVec_apply,axis,Pi.single_apply,Matrix.single_apply] <;>
    nlinarith only [h]

/-- The second reflection fixes the image of the first vector. -/
theorem two_mirrors (ha : radius a = 1) (hb : radius b = 1) (hab : a ⬝ᵥ b = 0)
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    ∃ w z : Point 2, (mirror z).motion ((mirror w).motion a) = e ∧
      (mirror z).motion ((mirror w).motion b) = f := by
  let w := a - e
  have hw : (mirror w).motion a = e :=
    mirror_compare (by rw [← radius_sq, ← radius_sq, ha, he])
  let z := (mirror w).motion b - f
  have hz : e ⬝ᵥ z = 0 := by
    rw [show z = _ from rfl, dotProduct_sub, hd, ← hw, mirror_dot, hab, sub_zero]
  exact ⟨w,z,by rw [hw, mirror_apply, hz, mul_zero, zero_div, zero_smul, sub_zero],
    mirror_compare (by rw [← radius_sq, ← radius_sq, mirror_radius, hb, hf])⟩

theorem from_diagonal (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    ∃ w z : Point 2, (mirror z).motion ((mirror w).motion plus) = e ∧
      (mirror z).motion ((mirror w).motion minus) = f :=
  two_mirrors plus_radius minus_radius plus_dot_minus he hf hd

/-- A predicate stable under simultaneous reflections can be checked on
one diagonal frame. This also applies to estimates and limit statements. -/
theorem propagate {P : Point 2 → Point 2 → Prop}
    (h : ∀ w a b : Point 2, radius a = 1 → radius b = 1 → a ⬝ᵥ b = 0 →
      P a b → P ((mirror w).motion a) ((mirror w).motion b)) (h₀ : P plus minus)
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) : P e f := by
  obtain ⟨w,z,hw,hz⟩ := from_diagonal he hf hd
  rw [← hw, ← hz]
  exact h z _ _ ((mirror_radius _ _).trans plus_radius)
    ((mirror_radius _ _).trans minus_radius) ((mirror_dot _ _ _).trans plus_dot_minus)
    (h w plus minus plus_radius minus_radius plus_dot_minus h₀)

theorem transfer {E : Type*} [SMul ℝ E]
    (T : Point 2 → E → E) (Γ : Point 2 → Point 2 → E) (S : Tensor → E) {c : ℝ}
    (hT : ∀ w z, T w (c • z) = c • T w z)
    (hΓ : ∀ w a b : Point 2, radius a = 1 → radius b = 1 → a ⬝ᵥ b = 0 →
      Γ ((mirror w).motion a) ((mirror w).motion b) = T w (Γ a b))
    (hS : ∀ w H, S (transform (householder w) H) = T w (S H))
    (hbase : Γ plus minus = c • S (shear plus minus))
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    Γ e f = c • S (shear e f) := by
  refine propagate (P := fun a b => Γ a b = c • S (shear a b)) ?_ hbase he hf hd
  intro w a b ha hb hab h
  rw [hΓ w a b ha hb hab, h, hT, ← hS, transform_shear, mirror_motion, mirror_motion]

end StressTensor.Primary.Frame
end
