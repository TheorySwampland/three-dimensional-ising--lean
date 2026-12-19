module

public import StressTensor.IsingIII.PrimaryField.Exchange
public import UniqueCFT.Conformal.Radial.ProductPole
public import UniqueCFT.Conformal.Radial.PrimaryReflect
public import StressTensor.Shear.Matrix.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A magnetic factor reflected through the unit sphere. Only the
magnetic mode is used as a primary here. The varying Kelvin image
radii are returned to a common radius in exterior pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Coupling
open RadialSpin.Odd.Density
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s : ℝ} {n : ℕ} {Y : Config 2 n}

open UniqueCFT
open UniqueCFT.Kelvin (radius_inv)
open Shear.Element (point point_pair point_inside point_bounded magnetic_primary)

def reflected (Y : Config 2 n) : Config 2 n := fun i => Kelvin.inv (Y i)

def weight (Δ : ℝ) (Y : Config 2 n) : ℝ := ∏ i, sqLength (Y i) ^ (-Δ)

theorem far_ne {y : Point 2} (hy : 1 < radius y) : y ≠ 0 := by
  intro he
  simp [he,radius_is_norm] at hy
  exact (not_lt_of_ge zero_le_one) hy

theorem reflected_injective (hi : Function.Injective Y) : Function.Injective (reflected Y) :=
  Kelvin.inv_bijective.injective.comp hi

theorem reflected_inside (hy : ∀ i, 1 < radius (Y i)) (i : Fin n) :
    radius (reflected Y i) < 1 := by
  rw [reflected, radius_inv (far_ne (hy i))]
  exact inv_lt_one_of_one_lt₀ (hy i)

theorem weight_pos (Δ : ℝ) (hy : ∀ i, 1 < radius (Y i)) : 0 < weight Δ Y :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sqLength_pos (far_ne (hy i))) _

theorem reflected_radius {y : Point 2} (hy : 1 < radius y) (hs : 0 < s) :
    0 < (sqLength y)⁻¹*s ∧ (sqLength y)⁻¹*s ≤ s := by
  have hq : 1 ≤ sqLength y := by rw [← radius_sq]; nlinarith only [hy]
  exact ⟨mul_pos (inv_pos.mpr (sqLength_pos (far_ne hy))) hs,
    mul_le_of_le_one_left hs.le (inv_le_one_of_one_le₀ hq)⟩

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {φ : TemperedField ≃ᵐ TemperedField} (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hφ : Kelvin.Reads μ Δ φ) {y : Point 2} {m : Space μ}

include hφ in
theorem reflected_local (hy : 1 < radius y) (hs : 0 < s) (hs' : s ≤ 1/2) :
    pull hp (point hμ hcf.1 m y s) ∈ localSpace μ (insideAt (Kelvin.inv y) (2*s)) := by
  have ht := (reflected_radius hy hs).2
  have hu : s ≤ radius y / 2 := by linarith
  apply (hφ.local_record hμ hp (U := insideAt y s) ?_).local_lp hp
    (point_inside hμ hcf.1 m y hs)
  intro x hx hn
  have hi := inv_ball_double (far_ne hy) hs hu hx hn
  exact lt_of_lt_of_le hi (mul_le_mul_of_nonneg_left ht zero_le_two)

theorem weight_normalization {q : ℝ} (hq : 0 < q) (hs : 0 < s) (Δ : ℝ) :
    q ^ (-Δ) * ((q⁻¹*s)^Δ)⁻¹ = (s^Δ)⁻¹ := by
  rw [Real.mul_rpow (inv_pos.mpr hq).le hs.le, Real.inv_rpow hq.le,
    Real.rpow_neg hq.le, mul_inv, inv_inv, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq Δ).ne']

include hφ in
theorem reflected_pair (he : φ.symm = φ) (hm : Mode hcf.1 Δ m)
    (hv : ∀ x, reflect hμ x m = m) (hy : 1 < radius y) (hs : 0 < s) (hs' : s ≤ 1/2)
    (X : Ambient μ) (hx : X ∈ localSpace μ (outsideAt (Kelvin.inv y) (2*s))) :
    ⟪pull hp (point hμ hcf.1 m y s),X⟫ =
      ⟪sqLength y ^ (-Δ) • point hμ hcf.1 m (Kelvin.inv y) s,X⟫ := by
  obtain ⟨ht,ht'⟩ := reflected_radius hy hs
  have hu : s ≤ radius y / 2 := by linarith
  have hz := localSpace_mono μ (show outsideAt (Kelvin.inv y) (2*s) ⊆
      outsideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*s)) from
    fun _ hz => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht' zero_le_two) hz) hx
  have hi := Primary.invert_at hμ hcf hp hφ he (magnetic_primary hμ hcf hm)
    (far_ne hy) hs hu hz
  rw [hv y] at hi
  have hz' := localSpace_mono μ (show outsideAt (Kelvin.inv y) (2*s) ⊆
    outsideAt (Kelvin.inv y) s from fun _ hz => lt_of_le_of_lt (by linarith : s ≤ 2*s) hz) hx
  rw [real_inner_smul_left (point hμ hcf.1 m (Kelvin.inv y) s) X _,
    ← point_pair hμ hcf hm ht ht' hz',point,point,map_smul,
    real_inner_smul_left,real_inner_smul_left,hi,← mul_assoc,
    weight_normalization (sqLength_pos (far_ne hy)) hs]

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.reflected
#check @StressTensor.IsingIII.PrimaryField.weight
#check @StressTensor.IsingIII.PrimaryField.far_ne
#check @StressTensor.IsingIII.PrimaryField.reflected_injective
#check @StressTensor.IsingIII.PrimaryField.reflected_inside
#check @StressTensor.IsingIII.PrimaryField.weight_pos
#check @StressTensor.IsingIII.PrimaryField.reflected_radius
#check @StressTensor.IsingIII.PrimaryField.reflected_local
#check @StressTensor.IsingIII.PrimaryField.weight_normalization
#check @StressTensor.IsingIII.PrimaryField.reflected_pair

#print axioms StressTensor.IsingIII.PrimaryField.reflected
#print axioms StressTensor.IsingIII.PrimaryField.weight
#print axioms StressTensor.IsingIII.PrimaryField.far_ne
#print axioms StressTensor.IsingIII.PrimaryField.reflected_injective
#print axioms StressTensor.IsingIII.PrimaryField.reflected_inside
#print axioms StressTensor.IsingIII.PrimaryField.weight_pos
#print axioms StressTensor.IsingIII.PrimaryField.reflected_radius
#print axioms StressTensor.IsingIII.PrimaryField.reflected_local
#print axioms StressTensor.IsingIII.PrimaryField.weight_normalization
#print axioms StressTensor.IsingIII.PrimaryField.reflected_pair
