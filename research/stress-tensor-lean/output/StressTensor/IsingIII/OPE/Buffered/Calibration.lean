module

public import StressTensor.IsingIII.RealTime.Source
import StressTensor.Shear.Fusion.Main
import StressTensor.Cone.Main
import StressTensor.Sign.Main

/-! The prescribed source already spans the cubic shear line on its
variance sphere. Project the magnetic pair onto this line, then use
the separated two- and three-point readings to recover the coefficient. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion Primary.Frame
open Primary (shear)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)

private theorem source_stress_frame :
    StressFrame ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) D.data D.W := by
  have hf : Shear.Sector ((Probe.full h p).isSubsequentialScalingLimit ha)
      (D.W Native.face) := by
    refine ⟨D.tensor.even _, ?_, ?_, ?_, ?_⟩
    · rw [← D.tensor.mirror, Native.axis_transform, ite_eq_right (by decide), map_neg]
    · rw [← D.tensor.mirror, Native.axis_transform, ite_eq_right (by decide), map_neg]
    · rw [← D.tensor.mirror, Native.axis_transform, ite_eq_left rfl]
    · rw [← D.tensor.mirror, Native.face_swap, D.tensor.symmetric]
  have he : D.W (shear plus minus) = (2 : ℝ) • D.W Native.face := by
    rw [shear_eq, map_add, ← Matrix.transpose_single 0 1 (1 : ℝ), D.tensor.symmetric, two_smul]
    rfl
  refine ⟨?_, D.tensor.mirror, fun _ _ _ _ => rfl⟩
  change Shear.Direction _ _ (D.W (shear plus minus))
  rw [he]
  exact ⟨hf.smul 2, Shear.mode_smul (D.tensor.mode _) 2,
    smul_ne_zero two_ne_zero (D.tensor.face_ne_zero D.nonzero)⟩

/-- Simplicity gives a coefficient even before evaluating the
three-point reading. No separate nonvanishing test of the pair is needed. -/
private theorem exists_source_fusion : ∃ c : ℝ, Joint.ShellFusion D.data Δ c := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hcf := Probe.conformal h p
  have hf : PairFrame hμ hcf.1 D.data :=
    family_frame hμ hcf h (Probe.full h p) (Probe.representative_family h p) (Probe.magnetic h p)
  have hu := source_stress_frame D
  let x := D.W (shear plus minus)
  let y := component hcf.1 3 (pairState hcf.1 D.data plus minus)
  have hx : Shear.Direction hμ hcf.1 x := hu.direction
  have hy : Shear.Sector hμ y := hf.sector.at_level hcf 3
  have hm : Mode hcf.1 3 y := component_mode hμ hcf 3 _
  let c := ⟪x,y⟫ / ⟪x,x⟫
  have he : y = c • x := by
    apply sub_eq_zero.mp
    refine Cone.simple_on_probe h p ha x _ hx.sector hx.mode (hy.sub (hx.sector.smul c))
      (Shear.mode_sub hm (Shear.mode_smul hx.mode c)) ?_ hx.nonzero
    rw [inner_sub_right, real_inner_smul_right x x c, show c = _ from rfl,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx.nonzero), sub_self]
  refine ⟨_, shell_fusion hcf hf hu (c := c) ?_⟩
  intro e f h₁ h₂ hd
  refine transfer (fun w => reflect hμ w)
    (fun u v => component hcf.1 3 (pairState hcf.1 D.data u v)) D.W
    (fun _ _ => map_smul _ _ _) ?_ hu.mirror he h₁ h₂ hd
  intro w u v hu hv _
  rw [hf.reflect_state w hu hv, Shear.component_reflect hμ hcf]

/-- Half-separation fusion on the prescribed source, in the units of
any positive calibration representing the magnetic witness. -/
theorem source_fusion {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Joint.ShellFusion D.data Δ (-(3 * Δ) / (Real.pi * C)) := by
  obtain ⟨c,hc⟩ := exists_source_fusion D
  have hratio := Sign.coefficient (hc.fusion D.coherent (D.represents hℓ hT))
    hT.magneticThreePoint hT.stressTwoPoint
  have hn : -(3 * Δ) / Real.pi ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Probe.dimension_pos h).ne'))
      Real.pi_pos.ne'
  have hC : C ≠ 0 := (mul_ne_zero_iff.mp (hratio.trans_ne hn)).2
  rwa [← div_div, ← hratio, mul_div_cancel_right₀ _ hC]

end StressTensor.IsingIII.OPE.Buffered
