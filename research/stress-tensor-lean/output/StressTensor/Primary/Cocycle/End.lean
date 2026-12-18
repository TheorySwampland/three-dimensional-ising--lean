module

public import StressTensor.Primary.Cocycle.Geometry

/-! Exact inversion of a short axial or transverse magnetic pair. The
two endpoints move to a pair with the same relative aperture. The
product of the two radius factors converts its new half-length back to
the original one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Kelvin (inv)

variable {s t : ℝ} {u v : Point 2}

private theorem radius_multiple (hs : 0 < s) (hu : radius u = 1) : radius (s • u) = s := by
  apply (sq_eq_sq₀ (show 0 ≤ radius (s • u) from Real.sqrt_nonneg _) hs.le).mp
  rw [radius_sq, sqLength_smul, ← radius_sq, hu, one_pow, mul_one]

theorem axis_end (hs : 0 < s) (ht : 0 < t) (hlt : t < 1) (hu : radius u = 1) :
    let p := s⁻¹ • u
    let r := s⁻¹ * t
    let z := s / (1 - t ^ 2)
    inv (p + r • (-u)) = z • u + (z * t) • u ∧
    inv (p - r • (-u)) = z • u - (z * t) • u ∧
    radius (p + r • (-u)) * radius (p - r • (-u)) * (z * t) = r := by
  dsimp only
  have hp : 0 < 1 - t := sub_pos.mpr hlt
  have hm : 0 < 1 + t := by positivity
  have hd : 0 < 1 - t ^ 2 := by nlinarith [mul_pos hp hm]
  have he : s⁻¹ • u + (s⁻¹ * t) • (-u) = ((1 - t) / s) • u := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring
  have hf : s⁻¹ • u - (s⁻¹ * t) • (-u) = ((1 + t) / s) • u := by
    rw [smul_neg, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  rw [he, hf, Kelvin.inv, Kelvin.inv, radius_multiple (div_pos hp hs) hu,
    radius_multiple (div_pos hm hs) hu, smul_smul, smul_smul, ← add_smul, ← sub_smul]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp
    ring
  · field_simp
    ring

private theorem side_sq (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1)
    (huv : u ⬝ᵥ v = 0) (t : ℝ) :
    radius (s⁻¹ • u + (s⁻¹ * t) • v) ^ 2 = (1 + t ^ 2) / s ^ 2 := by
  have hu' : u ⬝ᵥ u = 1 := by rw [← radius_sq_eq_dotProduct, hu, one_pow]
  have hv' : v ⬝ᵥ v = 1 := by rw [← radius_sq_eq_dotProduct, hv, one_pow]
  simp only [radius_sq_eq_dotProduct, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v u, huv, hu', hv']
  field_simp
  ring

theorem side_end (hs : 0 < s) (ht : 0 < t) (hu : radius u = 1) (hv : radius v = 1)
    (huv : u ⬝ᵥ v = 0) :
    let p := s⁻¹ • u
    let r := s⁻¹ * t
    let z := s / (1 + t ^ 2)
    inv (p + r • v) = z • u + (z * t) • v ∧
    inv (p - r • v) = z • u - (z * t) • v ∧
    radius (p + r • v) * radius (p - r • v) * (z * t) = r := by
  dsimp only
  have hd : 0 < 1 + t ^ 2 := add_pos zero_lt_one (sq_pos_of_pos ht)
  have hp := side_sq hs hu hv huv t
  have hm : radius (s⁻¹ • u - (s⁻¹ * t) • v) ^ 2 = (1 + t ^ 2) / s ^ 2 := by
    simpa only [mul_neg, neg_smul, ← sub_eq_add_neg, neg_sq] using side_sq hs hu hv huv (-t)
  have he := (sq_eq_sq₀ (show 0 ≤ radius (s⁻¹ • u + (s⁻¹ * t) • v) from Real.sqrt_nonneg _)
    (show 0 ≤ radius (s⁻¹ • u - (s⁻¹ * t) • v) from Real.sqrt_nonneg _)).mp (hp.trans hm.symm)
  rw [Kelvin.inv, Kelvin.inv, hp, hm, smul_add, smul_sub]
  have h₁ : ((1 + t ^ 2) / s ^ 2)⁻¹ * s⁻¹ = s / (1 + t ^ 2) := by field_simp
  have h₂ : ((1 + t ^ 2) / s ^ 2)⁻¹ * (s⁻¹ * t) = s / (1 + t ^ 2) * t := by rw [← mul_assoc, h₁]
  simp only [smul_smul, h₁, h₂, he, ← sq, hm, true_and]
  field_simp

end StressTensor.Primary.Cocycle
end
