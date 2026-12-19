module

public import StressTensor.IsingIII.TTT.Axis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Each separated triple admits a common orthogonal frame and scale
chosen from the positions alone. In that frame its normalized kernel
is exactly the axial trilinear form on three transported tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT

variable {K : Kernel} {u x y v w : Point 2} {Q : Tensor} {r : ℝ}

theorem pair_frame (h : IsAdmissible K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (hd : r • Q.mulVec pole = w - v)
    (A B C : Tensor) :
    pair K v w A B C = axial K (transform Q.transpose A) (transform Q.transpose B)
      (transform (inversionMatrix pole) (transform Q.transpose C)) := by
  let b := v - (w - v)
  have h₁ : v - b = w - v := sub_sub_cancel _ _
  have h₂ : w - b = (2 : ℝ) • (w - v) := by unfold b; rw [two_smul]; abel
  have hd' := sub_ne_zero.mpr hvw.symm
  have hvb : v ≠ b := sub_ne_zero.mp (by rw [h₁]; exact hd')
  have hwb : w ≠ b := sub_ne_zero.mp (by rw [h₂]; exact smul_ne_zero two_ne_zero hd')
  have hs := pair_similarity h pole_ne pole_twice pole_distinct hQ hr
    (transform Q.transpose A) (transform Q.transpose B) (transform Q.transpose C)
  have ht (M : Tensor) : transform Q (transform Q.transpose M) = M := by
    rw [transform_comp, mul_eq_one_symm hQ, transform_id]
  rw [mulVec_smul, smul_comm r (2 : ℝ), hd, ht, ht, ht, axis_pair h] at hs
  rw [← pair_shift h hv hw hvw hvb hwb, h₁, h₂, hs]

/-- Relative displacement in the chart centered at the third stress. -/
def displacement (u x y : Point 2) : Point 2 := Kelvin.inv (x - y) - Kelvin.inv (u - y)

theorem displacement_ne (hux : u ≠ x) : displacement u x y ≠ 0 :=
  sub_ne_zero.mpr (Kelvin.inv_bijective.1.ne (sub_left_inj.not.mpr hux.symm))

theorem frame_exists (hux : u ≠ x) (y : Point 2) :
    ∃ (Q : Tensor) (r : ℝ), Q.transpose * Q = 1 ∧ 0 < r ∧
      r • Q.mulVec pole = displacement u x y := by
  have hd := displacement_ne (y := y) hux
  obtain ⟨Q, hQ, he⟩ := exists_orthogonal_direction pole_radius hd
  exact ⟨Q, _, hQ, radius_pos_of_ne _ hd, he⟩

def carry (Q : Tensor) (u y : Point 2) (A : Tensor) : Tensor :=
  transform Q.transpose (transform (inversionMatrix (u - y)) A)

def carryLast (Q : Tensor) (C : Tensor) : Tensor :=
  transform (inversionMatrix pole) (transform Q.transpose C)

/-- The frame can be chosen once for all polarizations and all admissible kernels. -/
theorem reduced_frame (h : IsAdmissible K) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (hd : r • Q.mulVec pole = displacement u x y)
    (A B C : Tensor) :
    reduced K u x y A B C = axial K (carry Q u y A) (carry Q x y B) (carryLast Q C) := by
  rw [to_pair h hux huy hxy]
  exact pair_frame h (inv_ne (sub_ne_zero.mpr huy)) (inv_ne (sub_ne_zero.mpr hxy))
    (Kelvin.inv_bijective.1.ne (sub_left_inj.not.mpr hux)) hQ hr hd _ _ _

end StressTensor.IsingIII.TTT
end
