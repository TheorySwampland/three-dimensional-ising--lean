module

public import StressTensor.IsingIII.TTT.Weight
public import StressTensor.Primary.Cocycle.Rotation

/-! Finite coordinates inverted about the third insertion. A common shift
of the two inverted points leaves the reduced trilinear form unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT
open StressTensor.Primary.Cocycle
open StressTensor.ThreePoint (scaled_radius)

variable {K : Kernel} {v w b u x y : Point 2} {Q : Tensor} {r : ℝ}

/-- Two finite points in the inverted chart. Its origin is excluded and
the third tensor stays at the finite point zero in the original chart. -/
def pair (K : Kernel) (v w : Point 2) (A B C : Tensor) : ℝ :=
  reduced K (Kelvin.inv v) (Kelvin.inv w) 0
    (transform (inversionMatrix v) A) (transform (inversionMatrix w) B) C

theorem inv_ne (hv : v ≠ 0) : Kelvin.inv v ≠ 0 := mt Kelvin.inv_eq_zero.mp hv

theorem pair_shift (h : IsAdmissible K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hvb : v ≠ b) (hwb : w ≠ b) (A B C : Tensor) :
    pair K (v - b) (w - b) A B C = pair K v w A B C := by
  by_cases hb : b = 0
  · simp [hb]
  have hs := reduced_similarity h (Kelvin.inv_bijective.1.ne hvw) (inv_ne hv) (inv_ne hw)
    (reflection_orthogonal hb) (sqLength_pos hb) b
    (transform (inversionMatrix v) A) (transform (inversionMatrix w) B) C
  rw [mulVec_zero, smul_zero, zero_add] at hs
  have h₁ : chart b v ≠ b := by simpa only [chart_zero] using (chart_injective hb).ne hv
  have h₂ : chart b w ≠ b := by simpa only [chart_zero] using (chart_injective hb).ne hw
  have h₃ := (chart_injective hb).ne hvw
  have hi := reduced_inversion h h₃ h₁ h₂ (chart_ne hb hvb) (chart_ne hb hwb) hb
    (transform (inversionMatrix b) (transform (inversionMatrix v) A))
    (transform (inversionMatrix b) (transform (inversionMatrix w) B))
    (transform (inversionMatrix b) C)
  rw [shift_polarization hb hv hvb, shift_polarization hb hw hwb, reflection_transform hb] at hi
  have ht := reduced_translate h (Kelvin.inv_bijective.1.ne h₃) (Kelvin.inv_bijective.1.ne h₁)
    (Kelvin.inv_bijective.1.ne h₂) (Kelvin.inv b)
    (transform (inversionMatrix (v - b)) A) (transform (inversionMatrix (w - b)) B) C
  rw [shift_position hb hv hvb, shift_position hb hw hwb, sub_self] at ht
  exact ht.trans (hi.trans hs)

private theorem inv_similarity (hQ : Q.transpose * Q = 1) (hr : 0 < r) (v : Point 2) :
    Kelvin.inv (r • Q.mulVec v) = r⁻¹ • Q.mulVec (Kelvin.inv v) := by
  rw [Kelvin.inv, Kelvin.inv, scaled_radius hr, radius_mulVec hQ, mulVec_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp

theorem pair_similarity (h : IsAdmissible K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (A B C : Tensor) :
    pair K (r • Q.mulVec v) (r • Q.mulVec w) (transform Q A) (transform Q B) (transform Q C) =
      pair K v w A B C := by
  have hs := reduced_similarity h (Kelvin.inv_bijective.1.ne hvw) (inv_ne hv) (inv_ne hw)
    hQ (inv_pos.mpr hr) 0 (transform (inversionMatrix v) A) (transform (inversionMatrix w) B) C
  rw [pair, inv_similarity hQ hr, inv_similarity hQ hr, reflection_scale hr.ne',
    reflection_scale hr.ne', reflection_transport hQ, reflection_transport hQ]
  simpa only [pair, add_zero, mulVec_zero, smul_zero] using hs

theorem reflection_inv (hv : v ≠ 0) : inversionMatrix (Kelvin.inv v) = inversionMatrix v :=
  reflection_scale (inv_ne_zero (pow_ne_zero 2 (radius_pos_of_ne _ hv).ne')) _

theorem to_pair (h : IsAdmissible K) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B C : Tensor) :
    reduced K u x y A B C = pair K (Kelvin.inv (u - y)) (Kelvin.inv (x - y))
      (transform (inversionMatrix (u - y)) A) (transform (inversionMatrix (x - y)) B) C := by
  have hu := sub_ne_zero.mpr huy
  have hx := sub_ne_zero.mpr hxy
  rw [pair, Kelvin.inv_inv, Kelvin.inv_inv, reflection_inv hu, reflection_inv hx,
    reflection_transform hu, reflection_transform hx, ← reduced_translate h hux huy hxy y,
    sub_self]

end StressTensor.IsingIII.TTT
end
