module

public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Basic
public import StressTensor.IsingIII.RadialSpin.Proportional
import StressTensor.IsingIII.RadialSpin.Odd.Two
import StressTensor.IsingIII.RadialSpin.Odd.Orientation.Main
import StressTensor.IsingIII.RadialSpin.Odd.OrientationMode.Mirror
import StressTensor.IsingIII.RadialSpin.Pseudo.Main
import StressTensor.Shear.Tilt

/-! Decompose first by spin reversal, then by central inversion.
The odd current theorem and the double-mirror theorem eliminate the
two unwanted summands on the prescribed magnetic sphere. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}

private theorem turn_spin {p : NormalizationTest} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (i j : Fin 3) (t : ℝ) (x : Space μ) :
    spin hμ (turn hμ i j t x) = turn hμ i j t (spin hμ x) := by
  apply Subtype.ext
  simp only [turn_apply, spin_val, reflect_val, Shear.reflect_spin]

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)}

/-- Subtracting the spin reversal preserves proper rotations and primarity. -/
theorem PrimaryTensor.even
    (hW : PrimaryTensor ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (A : Tensor) : UniqueCFT.Radial.Even ((Probe.full h p).isSubsequentialScalingLimit ha) (W A) := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  let U := W - (spin hμ).toLinearMap.comp W
  have hu (B : Tensor) : U B = W B - spin hμ (W B) := rfl
  have hz : U = 0 := Odd.spin_two_zero h p ha U
    (fun B => by rw [hu, hu, hW.symmetric])
    (by rw [hu, hW.traceless, map_zero, sub_zero])
    (fun B => by rw [hu, map_sub, spin_twice, neg_sub])
    (fun B => (hW.primary B).sub hμ ((hW.primary B).spin_primary hμ))
    (fun i j hij t B => by rw [hu, hu, hW.rotation i j hij, map_sub, turn_spin])
  exact (sub_eq_zero.mp ((hu A).symm.trans (DFunLike.congr_fun hz A))).symm

/-- A proper tensor of rank two with negative inversion character is
a pseudotensor. Its spin-even part vanishes on this magnetic sphere. -/
theorem PrimaryTensor.inversion
    (hW : PrimaryTensor ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (A : Tensor) : invert ((Probe.full h p).isSubsequentialScalingLimit ha) (W A) = W A := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  let U := W - (invert hμ).toLinearMap.comp W
  have hu (B : Tensor) : U B = W B - invert hμ (W B) := rfl
  have he (B : Tensor) : spin hμ (W B) = W B := hW.even h p ha B
  have hr := Odd.signed_mirror_sub hμ W (Odd.inverted_mirror hμ hW.rotation)
  have hz : U = 0 := Pseudo.pseudotensor_zero h p ha U
    (fun B => by rw [hu, hu, hW.symmetric])
    (by rw [hu, hW.traceless, map_zero, sub_zero])
    (fun B => by rw [UniqueCFT.Radial.Even, hu, map_sub, spin_invert, he])
    (fun w hw B => (hr w hw B).trans (neg_one_smul ℝ (reflect hμ w (U B))))
    (fun B => ((hW.primary B).sub hμ ((hW.primary B).invert_primary hμ)).mode)
  exact (sub_eq_zero.mp ((hu A).symm.trans (DFunLike.congr_fun hz A))).symm

/-- Both parity conditions of the ordinary multiplet follow from
primarity and covariance under rotations in the three coordinate planes. -/
theorem PrimaryTensor.multiplet
    (hW : PrimaryTensor ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W) :
    Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  refine ⟨hW.symmetric, hW.traceless, hW.even h p ha, ?_, fun A => (hW.primary A).mode⟩
  intro w A
  by_cases hw : w = 0
  · subst w
    have h₀ : householder 0 = 1 := by simp [householder, UniqueCFT.sqLength]
    rw [h₀, TwoPoint.transform_id, reflect_origin]
  rw [Odd.inverted_mirror hμ hW.rotation w hw, Odd.invert_reflect, hW.inversion h p ha]

end StressTensor.IsingIII.RadialSpin
