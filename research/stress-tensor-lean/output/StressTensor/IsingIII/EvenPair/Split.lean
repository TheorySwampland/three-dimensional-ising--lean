module

public import StressTensor.IsingIII.EvenPair.Marginal
public import StressTensor.IsingIII.EvenPair.Radial.Center
public import StressTensor.IsingIII.EvenPair.Tensor.Factor

/-! Separating a joint reading into its two centered factors, each
one-factor marginal, and its constant contribution. -/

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
open Exterior (shellMap)

variable {μ : FieldLaw} {X Y : Plane.Place} {r u C D : ℝ}
    (c : ComparisonAt μ X Y r C) (k : ComparisonAt μ X Y u D)

theorem vacuum_right (f : Window μ X u) :
    (k.pair f ⟨(vacuum μ).val, vacuum_local μ _⟩).val = f.val := by
  apply Lp.ext
  refine (k.pair_ae _ _).trans ?_
  filter_upwards [Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)] with ω hw
  change f.val ω * (Lp.const 2 μ.toMeasure (1 : ℝ)) ω = _
  rw [hw, Function.const_apply, mul_one]

theorem vacuum_left (g : Window μ Y u) :
    (k.pair ⟨(vacuum μ).val, vacuum_local μ _⟩ g).val = g.val := by
  apply Lp.ext
  refine (k.pair_ae _ _).trans ?_
  filter_upwards [Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)] with ω hw
  change (Lp.const 2 μ.toMeasure (1 : ℝ)) ω * g.val ω = _
  rw [hw, Function.const_apply, one_mul]

theorem act_vacuum_right (A : Window μ X r →L[ℝ] Window μ X u)
    (w : JointWindow μ X Y r) :
    (c.act k A (vacuumMap μ Y r u) w).val = (A (c.leftSlice (vacuumCoeff μ Y r) w)).val := by
  rw [vacuumMap, c.act_smulRight_right, vacuum_right]

theorem act_vacuum_left (B : Window μ Y r →L[ℝ] Window μ Y u)
    (w : JointWindow μ X Y r) :
    (c.act k (vacuumMap μ X r u) B w).val = (B (c.rightSlice (vacuumCoeff μ X r) w)).val := by
  rw [vacuumMap, c.act_smulRight_left, vacuum_left]

theorem act_vacuum (w : JointWindow μ X Y r) :
    (c.act k (vacuumMap μ X r u) (vacuumMap μ Y r u) w).val =
      c.scalar (vacuumCoeff μ X r) (vacuumCoeff μ Y r) w • (vacuum μ).val := by
  rw [act_vacuum_left, vacuumMap_apply]
  rfl

set_option maxHeartbeats 700000 in
/-- No loss growing with the number of product summands occurs in this
identity. Both marginals are computed with the independent plane laws. -/
theorem shell_split (w : JointWindow μ X Y r) :
    (c.act k (shellMap μ X r u) (shellMap μ Y r u) w).val =
      (c.act k (centerMap μ X r u) (centerMap μ Y r u) w).val +
      (centerMap μ X r u (c.leftSlice (vacuumCoeff μ Y r) w)).val +
      (centerMap μ Y r u (c.rightSlice (vacuumCoeff μ X r) w)).val +
      c.scalar (vacuumCoeff μ X r) (vacuumCoeff μ Y r) w • (vacuum μ).val := by
  have hs (Z : Plane.Place) :
      shellMap μ Z r u = centerMap μ Z r u + vacuumMap μ Z r u := by
    apply ContinuousLinearMap.ext
    intro f
    rw [centerMap_eq, add_apply, sub_apply]
    exact (sub_add_cancel (shellMap μ Z r u f) (vacuumMap μ Z r u f)).symm
  rw [hs X, hs Y, c.act_add_left, c.act_add_right, c.act_add_right]
  simp only [add_apply, Submodule.coe_add]
  rw [act_vacuum, act_vacuum_right, act_vacuum_left]
  simp only [add_assoc]

#check @vacuum_right
#print axioms vacuum_right
#check @vacuum_left
#print axioms vacuum_left
#check @act_vacuum_right
#print axioms act_vacuum_right
#check @act_vacuum_left
#print axioms act_vacuum_left
#check @act_vacuum
#print axioms act_vacuum
#check @shell_split
#print axioms shell_split

end StressTensor.IsingIII.EvenPair
end
