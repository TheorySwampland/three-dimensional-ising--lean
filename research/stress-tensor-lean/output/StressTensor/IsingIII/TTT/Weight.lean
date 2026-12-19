module

public import StressTensor.IsingIII.TTT.Basis
public import StressTensor.ThreePoint.Weight

/-! The product of the three distances, cubed, removes every scalar
similarity and inversion factor. Only the changes of frame remain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT
open StressTensor.ThreePoint (similarity_radius scaled_radius)

variable {K : Kernel} {u x y : Point 2} {Q : Tensor} {r : ℝ}

theorem injective_triple (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    Function.Injective ![u, x, y] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem triple_map {E F : Type*} (f : E → F) (a b c : E) :
    (fun i => f (![a, b, c] i)) = ![f a, f b, f c] := by
  funext i
  fin_cases i <;> rfl

theorem triple_zip {E F G : Type*} (f : E → F → G) (a b c : E) (d e g : F) :
    (fun i => f (![a, b, c] i) (![d, e, g] i)) = ![f a d, f b e, f c g] := by
  funext i
  fin_cases i <;> rfl

theorem triple_eta {E : Type*} (f : Fin 3 → E) : ![f 0, f 1, f 2] = f := by
  funext i
  fin_cases i <;> rfl

def weight (u x y : Point 2) : ℝ :=
  (4 * Real.pi) ^ 3 * (radius (u - x) * radius (u - y) * radius (x - y)) ^ 3

def reduced (K : Kernel) (u x y : Point 2) (A B C : Tensor) : ℝ :=
  weight u x y * K ![u, x, y] ![A, B, C]

theorem weight_pos (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) : 0 < weight u x y :=
  mul_pos (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
    (pow_pos (mul_pos (mul_pos (radius_pos_of_ne _ (sub_ne_zero.mpr hux))
      (radius_pos_of_ne _ (sub_ne_zero.mpr huy))) (radius_pos_of_ne _ (sub_ne_zero.mpr hxy))) _)

theorem radius_rev (x y : Point 2) : radius (x - y) = radius (y - x) := by
  rw [← neg_sub y x]
  simp only [radius, Pi.neg_apply, neg_sq]

theorem reduced_similarity (h : IsAdmissible K) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (v : Point 2) (A B C : Tensor) :
    reduced K (r • Q.mulVec u + v) (r • Q.mulVec x + v) (r • Q.mulVec y + v)
      (transform Q A) (transform Q B) (transform Q C) = reduced K u x y A B C := by
  have he := h.similarity _ (injective_triple hux huy hxy) ![A, B, C] Q v r hQ hr
  rw [triple_map (fun z => r • Q.mulVec z + v), triple_map (transform Q)] at he
  rw [reduced, he, weight, similarity_radius hr hQ, similarity_radius hr hQ,
    similarity_radius hr hQ, reduced, weight, Real.rpow_neg hr.le]
  norm_num
  field_simp

theorem reduced_translate (h : IsAdmissible K) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (v : Point 2) (A B C : Tensor) :
    reduced K (u - v) (x - v) (y - v) A B C = reduced K u x y A B C := by
  simpa only [one_mulVec, one_smul, sub_eq_add_neg, transform_id] using
    reduced_similarity h hux huy hxy (Q := 1) (by simp) zero_lt_one (-v) A B C

theorem reduced_inversion (h : IsAdmissible K) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (A B C : Tensor) :
    reduced K (Kelvin.inv u) (Kelvin.inv x) (Kelvin.inv y)
      (transform (inversionMatrix u) A) (transform (inversionMatrix x) B)
      (transform (inversionMatrix y) C) = reduced K u x y A B C := by
  have he := h.inversion _ (injective_triple hux huy hxy) ![A, B, C]
    (by intro i; fin_cases i <;> assumption)
  rw [triple_map (fun z => (radius z ^ 2)⁻¹ • z),
    triple_zip (fun z M => transform (inversionMatrix z) M), Fin.prod_univ_three] at he
  simp only [cons_val_zero, cons_val_one, show ![u, x, y] 2 = y from rfl] at he
  rw [reduced, Kelvin.inv, Kelvin.inv, Kelvin.inv, he, weight, radius_sub_inversion hu hx,
    radius_sub_inversion hu hy, radius_sub_inversion hx hy, reduced, weight]
  have hu' := radius_pos_of_ne _ hu
  have hx' := radius_pos_of_ne _ hx
  have hy' := radius_pos_of_ne _ hy
  field_simp

end StressTensor.IsingIII.TTT
end
