module

public import StressTensor.IsingIII.EvenPair.Region
public import StressTensor.IsingIII.EvenPair.Tensor.Main

/-! Spin reversal of a union of two disjoint records. Averaging over
one independent marginal preserves evenness of a joint reading. The
marginal averages here do not use conditional independence of the disks. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open RadialSpin.Odd (insertAt)
open UniqueCFT.Diamond.Domain (HeatField)
open StressTensor.IsingIII.EvenPair.Radial
open StressTensor.IsingIII.EvenPair.Tensor (Comparison)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {X Y : Plane.Place} {r C : ℝ}
    (c : ComparisonAt μ X Y r C)

theorem joint_flip (w : JointWindow μ X Y r) :
    (c.act c (flipMap hμ X r) (flipMap hμ Y r) w).val = spinLp hμ w.val := by
  let i := (JointWindow μ X Y r).subtypeL
  have he : i.comp (c.act c (flipMap hμ X r) (flipMap hμ Y r)) =
      (spinLp hμ).toContinuousLinearMap.comp i := by
    refine c.ext fun f g => ?_
    rw [ContinuousLinearMap.comp_apply, c.act_pair]
    change (c.pair (flipMap hμ X r f) (flipMap hμ Y r g)).val =
      spinLp hμ (c.pair f g).val
    apply Lp.ext
    refine (c.pair_ae _ _).trans (EventuallyEq.trans ?_ (spinLp_ae hμ _).symm)
    filter_upwards [spinLp_ae hμ f.val, spinLp_ae hμ g.val,
      (neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (c.pair_ae f g)]
      with ω hf hg hfg
    change spinLp hμ f.val ω * spinLp hμ g.val ω = (c.pair f g).val (-ω)
    rw [hf, hg]
    exact hfg.symm
  exact DFunLike.congr_fun he w

theorem vacuumCoeff_flip (X : Plane.Place) (r : ℝ) (f : Window μ X r) :
    vacuumCoeff μ X r (flipMap hμ X r f) = vacuumCoeff μ X r f := by
  change ⟪(vacuum μ).val, spinLp hμ f.val⟫_ℝ = ⟪(vacuum μ).val, f.val⟫_ℝ
  simpa only [vacuum_spin] using (spinLp hμ).inner_map_map (vacuum μ).val f.val

theorem left_even {w : JointWindow μ X Y r} (hw : spinLp hμ w.val = w.val) :
    spinLp hμ (c.leftSlice (vacuumCoeff μ Y r) w).val =
      (c.leftSlice (vacuumCoeff μ Y r) w).val := by
  have he : (flipMap hμ X r).comp (c.leftSlice (vacuumCoeff μ Y r)) =
      (c.leftSlice (vacuumCoeff μ Y r)).comp
        (c.act c (flipMap hμ X r) (flipMap hμ Y r)) := by
    refine c.ext fun f g => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, c.act_pair,
      c.leftSlice_pair, c.leftSlice_pair, map_smul, vacuumCoeff_flip]
  have hx : c.act c (flipMap hμ X r) (flipMap hμ Y r) w = w :=
    Subtype.ext ((joint_flip hμ c w).trans hw)
  have hv := DFunLike.congr_fun he w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx] at hv
  exact congrArg Subtype.val hv

theorem right_even {w : JointWindow μ X Y r} (hw : spinLp hμ w.val = w.val) :
    spinLp hμ (c.rightSlice (vacuumCoeff μ X r) w).val =
      (c.rightSlice (vacuumCoeff μ X r) w).val := by
  have he : (flipMap hμ Y r).comp (c.rightSlice (vacuumCoeff μ X r)) =
      (c.rightSlice (vacuumCoeff μ X r)).comp
        (c.act c (flipMap hμ X r) (flipMap hμ Y r)) := by
    refine c.ext fun f g => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, c.act_pair,
      c.rightSlice_pair, c.rightSlice_pair, map_smul, vacuumCoeff_flip]
  have hx : c.act c (flipMap hμ X r) (flipMap hμ Y r) w = w :=
    Subtype.ext ((joint_flip hμ c w).trans hw)
  have hv := DFunLike.congr_fun he w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx] at hv
  exact congrArg Subtype.val hv

#check @joint_flip
#print axioms joint_flip
#check @vacuumCoeff_flip
#print axioms vacuumCoeff_flip
#check @left_even
#print axioms left_even
#check @right_even
#print axioms right_even

end StressTensor.IsingIII.EvenPair
end
