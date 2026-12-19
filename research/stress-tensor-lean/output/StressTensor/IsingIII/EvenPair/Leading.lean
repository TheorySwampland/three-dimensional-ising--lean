module

public import StressTensor.IsingIII.EvenPair.Split
public import StressTensor.IsingIII.EvenPair.Radial.Fixed
import Mathlib.Tactic.Ring

/-! The two centered contractions each start at the magnetic level.
Replacing both by the associated rank-one maps leaves a strictly
higher power. The coefficient of their product is taken on the input
balls alone, independently of the outer heat time. -/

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
open RadialSpin.Odd (magnet magnet_facts insert_bounded)
open Exterior (shellMap)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (H : IsMagneticCFTLimit ν z μ R Δ) (M : RealTime.Unit.Model μ R p)
    (ha : IsVanishingMesh a)
    {X Y : Plane.Place} {r u t C : ℝ}

local notation "η" => Probe.law μ p
local notation "lim₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "scale₀" => Probe.scale H p
local notation "conf₀" => Probe.conformal H p
local notation "m₀" => RadialSpin.Odd.magnet H p

variable (c : ComparisonAt (Probe.law μ p) X Y r C) (k : ComparisonAt (Probe.law μ p) X Y u C)

set_option maxHeartbeats 600000 in
theorem act_magnetic (hu : 0 < u) (w : JointWindow η X Y r) :
    (c.act k (magneticMap H p ha X r hu) (magneticMap H p ha Y r hu) w).val =
      c.scalar (magneticCoeff H p ha X r) (magneticCoeff H p ha Y r) w •
        pairLeg lim₀ scale₀ m₀ X Y u := by
  rw [magneticMap, magneticMap, c.act_smulRight, ContinuousLinearMap.smulRight_apply,
    Submodule.coe_smul_of_tower]
  apply congrArg (_ • ·)
  apply Lp.ext
  refine (k.pair_ae _ _).trans ?_
  have hm := (magnet_facts H p ha).2.2.1
  have hb : Joint.Capped (μ := η) (leg lim₀ scale₀ Δ m₀ X u) :=
    insert_bounded lim₀ scale₀ hm (Plane.join 0 X) u
  exact (Joint.Probe.packet_ae hb (leg lim₀ scale₀ Δ m₀ Y u)).symm

set_option maxHeartbeats 800000 in
theorem centered_error (D : Cutoff scale₀ Δ) (hr : 0 < r) (hu : r ≤ u)
    (w : JointWindow η X Y r) :
    ‖(c.act k (centerMap η X r u) (centerMap η Y r u) w).val -
        c.scalar (magneticCoeff H p ha X r) (magneticCoeff H p ha Y r) w •
          pairLeg lim₀ scale₀ m₀ X Y u‖ ≤
      (2*C) * (r/u)^(2*Δ + D.gap) * ‖w‖ := by
  have hu' := hr.trans_le hu
  have hq := div_pos hr hu'
  rw [← act_magnetic H ha c k hu' w]
  have ht := c.act_sub_apply_le k (centerMap η X r u) (centerMap η Y r u)
    (magneticMap H p ha X r hu') (magneticMap H p ha Y r hu') w
  rw [Real.mul_self_sqrt c.nonneg] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h₁ := mul_le_mul (D.magneticMap_error H p ha X hr hu)
    (centerMap_norm H p ha Y hr hu) (norm_nonneg (centerMap η Y r u)) (Real.rpow_nonneg hq.le _)
  have h₂ := mul_le_mul (magneticMap_norm H p ha X hr hu')
    (D.magneticMap_error H p ha Y hr hu)
    (norm_nonneg (centerMap η Y r u - magneticMap H p ha Y r hu')) (Real.rpow_nonneg hq.le _)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c.nonneg).trans_eq ?_
  rw [← Real.rpow_add hq, ← Real.rpow_add hq,
    show Δ + D.gap + Δ = 2*Δ + D.gap by ring,
    show Δ + (Δ + D.gap) = 2*Δ + D.gap by ring]
  ring

#check @act_magnetic
#print axioms act_magnetic
#check @centered_error
#print axioms centered_error

end StressTensor.IsingIII.EvenPair
end
