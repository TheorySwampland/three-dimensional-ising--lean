module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Spread
public import StressTensor.IsingIII.RadialSpin.Odd.Magnet.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Main
import StressTensor.IsingIII.RadialSpin.Odd.Response.Main
import StressTensor.IsingIII.RadialSpin.Odd.Collision.Main
import StressTensor.IsingIII.RadialSpin.Odd.Component.Main
import StressTensor.IsingIII.RadialSpin.Identification

/-! A nonzero primary current of positive degree cannot have zero
charges on all magnetic points. The test against the calibrated stress
is obtained on the same sphere and with the same magnetic unit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ d : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {J : Field (Probe.law η p)} {χ : RealTest}

/-- The mixed kernel with a stress slot has zero dilation flux by both
divergence equations. The stress Ward law evaluates that same flux as
the energy times the squared norm of the chosen current component. -/
theorem zero_of_neutral (hd : 0 < d)
    (hJ : Conserved ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) d J)
    (hχ : Cutoff χ)
    (hn : Neutral ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      d J (magnet h p) χ)
    (b c : Fin 3) (hp : UniqueCFT.Radial.Primary ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) d (J b c)) :
    J b c = 0 := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hcf := Probe.conformal h p
  obtain ⟨W, _, hW, hc, _, _, _, _, _, _, hT, hK⟩ := exists_realized_multiplet h p ha
  obtain ⟨_, _, hu, hu'⟩ := magnet_facts h p ha
  have ht := conserved_of_multiplet hμ hcf hW
  have htr := trace_of_multiplet hμ hcf hW
  have hs : (0:ℝ) < 1/1024 := by norm_num
  have hG := below_outside _ (J b c).property
  have hz := dilation_of_rotation_degree hμ hcf hJ ht htr hχ hs le_rfl hp
    (fun i j k l => hn.local_rotation hμ hcf hJ hχ hu hu' hs le_rfl
      (insert_small hμ hcf.1 3 (entries W k l) hs (by norm_num)) hG i j) b c
  have he := dilation_mode h p ha hW hc hT hK hχ hs le_rfl (hJ.mode b c) hG
  have hi : d * ⟪(J b c).val, (J b c).val⟫ = 0 := he.symm.trans hz
  exact Subtype.ext (inner_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hd.ne'))

end StressTensor.IsingIII.RadialSpin.Odd
end
