module

public import StressTensor.Primary.Motion
import StressTensor.TwoPoint.Span
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Polarization in the head slot. A single normal and its orthogonal
plane suffice to compare all axial components of a trace-free form. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open UniqueCFT.Kelvin (inv inv_bijective inv_eq_zero inv_inv)
open scoped Topology

variable {k m : ℕ} {Δ c : ℝ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {p e f : Point 2} {r : ℝ} {Q : Tensor}

theorem head_add (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (p : Point 2) (H J : Tensor) :
    head K x y A p (H+J) = head K x y A p H + head K x y A p J := by
  simpa only [head, Fin.update_cons_zero] using
    (K (k+1) m (Fin.cons p x) y).map_update_add (Fin.cons (0:Tensor) A) 0 H J

theorem head_smul (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (p : Point 2) (t : ℝ) (H : Tensor) :
    head K x y A p (t • H) = t * head K x y A p H := by
  simpa only [head, Fin.update_cons_zero, RingHom.id_apply, smul_eq_mul] using
    (K (k+1) m (Fin.cons p x) y).map_update_smul (Fin.cons (0:Tensor) A) 0 t H

theorem head_symm (hs : IsSymmetricTraceless K) (h : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) (H : Tensor) : head K x y A p H.transpose = head K x y A p H := by
  simpa only [head, Fin.cons_zero, Fin.update_cons_zero] using
    (hs _ _ _ _ h (Fin.cons H A) 0).1

theorem head_one (hs : IsSymmetricTraceless K) (h : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) : head K x y A p 1 = 0 := by
  simpa only [head, Fin.update_cons_zero] using (hs _ _ _ _ h (Fin.cons (0:Tensor) A) 0).2

theorem head_sub (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (p : Point 2) (H J : Tensor) :
    head K x y A p (H-J) = head K x y A p H - head K x y A p J := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ J, head_add, head_smul, neg_one_mul, sub_eq_add_neg]

theorem transform_shear (Q : Tensor) (e f : Point 2) :
    transform Q (shear e f) = shear (Q.mulVec e) (Q.mulVec f) := by
  unfold shear
  rw [← transform_dyad, ← transform_dyad, transform, transform, transform, mul_sub, sub_mul]

variable {x' : Config 2 k} {y' : Config 2 m} {A A' : Fin k → Tensor} {p' : Point 2} {a : ℝ}

private def defect (K : MixedKernel) (x x' : Config 2 k) (y y' : Config 2 m)
    (A A' : Fin k → Tensor) (p p' : Point 2) (Q : Tensor) (a : ℝ) : Tensor →ₗ[ℝ] ℝ where
  toFun H := head K x' y' A' p' (transform Q H) - a * head K x y A p H
  map_add' H J := by
    simp only [transform, mul_add, add_mul, head_add]
    ring
  map_smul' c H := by
    simp only [transform, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, head_smul,
      smul_eq_mul]
    ring

theorem head_of_dyad (hs : IsSymmetricTraceless K)
    (h : IsSeparated (Fin.cons p x) y) (h' : IsSeparated (Fin.cons p' x') y')
    (_hQ : Q.transpose * Q = 1)
    (he : ∀ e : Point 2, radius e = 1 → head K x' y' A' p' (transform Q (vecMulVec e e)) =
      a * head K x y A p (vecMulVec e e)) (H : Tensor) :
    head K x' y' A' p' (transform Q H) = a * head K x y A p H := by
  let D := defect K x x' y y' A A' p p' Q a
  have ht : D H.transpose = D H := by
    have hqt : transform Q H.transpose = (transform Q H).transpose := by
      simp [transform, transpose_mul, Matrix.mul_assoc]
    simp only [D, defect, LinearMap.coe_mk, AddHom.coe_mk, hqt, head_symm hs h', head_symm hs h]
  have hd : D (H + H.transpose) = 0 :=
    vanish_of_unit_dyad D (map_add _) (fun c S => map_smul _ c S)
      (fun u hu => sub_eq_zero.mpr (he u hu)) _ (by
        show (H + H.transpose).transpose = _
        rw [transpose_add, transpose_transpose, add_comm])
  rw [map_add, ht] at hd
  exact sub_eq_zero.mp (show D H = 0 by linarith)

theorem dot_rotate (hQ : Q.transpose * Q = 1) (e f : Point 2) :
    (Q.mulVec e) ⬝ᵥ (Q.mulVec f) = e ⬝ᵥ f := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

/-- Vanishing on the two transverse shears forces the axial evaluation to vanish. -/
theorem normal_zero (L : Tensor →ₗ[ℝ] ℝ) (hL : L 1 = 0) (he : radius e = 1)
    (hz : ∀ f : Point 2, radius f = 1 → e ⬝ᵥ f = 0 → L (shear e f) = 0) :
    L (vecMulVec e e) = 0 := by
  have hn : e ≠ 0 := by
    rintro rfl
    norm_num [radius] at he
  obtain ⟨B,hB,h⟩ := UniqueCFT.exists_orthogonal_direction axis_radius hn
  rw [he, one_smul] at h
  let a : Point 2 := ![0,1,0]
  let b : Point 2 := ![0,0,1]
  have hab (z : Point 2) (hr : radius z = 1) (hd : axis ⬝ᵥ z = 0) :
      L (transform B (vecMulVec z z)) = L (vecMulVec e e) := by
    have H := hz (B.mulVec z) ((radius_mulVec hB z).trans hr)
      (by rw [← h, dot_rotate hB, hd])
    rw [shear, map_sub, ← transform_dyad] at H
    exact (sub_eq_zero.mp H).symm
  have hsum : vecMulVec axis axis + vecMulVec a a + vecMulVec b b = (1 : Tensor) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [a,b,axis,vecMulVec_apply, Matrix.one_apply]
  have hv := congrArg (fun H => L (transform B H)) hsum
  have add (U V : Tensor) : transform B (U+V) = transform B U + transform B V := by
    simp only [transform, mul_add, add_mul]
  rw [add, add, map_add, map_add, transform_dyad, h,
    hab a (by norm_num [a, radius, Fin.sum_univ_succ]) (by rw [axis_dot]; rfl),
    hab b (by norm_num [b, radius, Fin.sum_univ_succ]) (by rw [axis_dot]; rfl),
    show transform B 1 = 1 by rw [transform,mul_one,mul_eq_one_symm hB], hL] at hv
  linarith

theorem head_of_shear (hs : IsSymmetricTraceless K)
    (h : IsSeparated (Fin.cons p x) y) (h' : IsSeparated (Fin.cons p' x') y')
    (hQ : Q.transpose * Q = 1)
    (he : ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
      head K x' y' A' p' (transform Q (shear e f)) = a * head K x y A p (shear e f))
    (H : Tensor) : head K x' y' A' p' (transform Q H) = a * head K x y A p H := by
  apply head_of_dyad hs h h' hQ _ H
  intro u hu
  let L := defect K x x' y y' A A' p p' Q a
  have hL : L 1 = 0 := by
    change head K x' y' A' p' (transform Q 1) - a * head K x y A p 1 = 0
    rw [transform, mul_one, mul_eq_one_symm hQ, head_one hs h', head_one hs h, mul_zero, sub_zero]
  exact sub_eq_zero.mp (normal_zero L hL hu fun v hv hd => sub_eq_zero.mpr (he u v hu hv hd))

end StressTensor.Primary
end
