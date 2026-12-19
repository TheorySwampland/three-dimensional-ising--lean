module

public import StressTensor.IsingIII.EvenPair.Leading
public import StressTensor.IsingIII.EvenPair.Vacuum
public import StressTensor.IsingIII.EvenPair.Exterior.Main
import Mathlib.Tactic.Linarith

/-! The two marginal terms and the doubly centered term after projection
to a fixed positive time. Their coefficients use the input radius only. -/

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

variable (c : ComparisonAt (Probe.law μ p) X Y r C)
    (k : ComparisonAt (Probe.law μ p) X Y u C)

set_option maxHeartbeats 600000 in
theorem wave_split (hr : 0 < r) (hu : r ≤ u) (hxy : 4*u < dist X Y) (ht : u < t)
    (w : JointWindow η X Y r) :
    realWave M lim₀ t w.val =
      realWave M lim₀ t (c.act k (centerMap η X r u) (centerMap η Y r u) w).val +
      realWave M lim₀ t (centerMap η X r u (c.leftSlice (vacuumCoeff η Y r) w)).val +
      realWave M lim₀ t (centerMap η Y r u (c.rightSlice (vacuumCoeff η X r) w)).val +
      c.scalar (vacuumCoeff η X r) (vacuumCoeff η Y r) w • GNS.vacuum R := by
  rw [← Exterior.wave_act M lim₀ conf₀ X Y hr hu hxy ht c k w, shell_split,
    map_add, map_add, map_add, map_smul, realWave_vacuum M lim₀ (hr.le.trans (hu.trans ht.le))]

theorem wave_centered_error (D : Cutoff scale₀ Δ) (hr : 0 < r) (hu : r ≤ u)
    (ht : u = legRadius X Y t) (w : JointWindow η X Y r) :
    ‖realWave M lim₀ t (c.act k (centerMap η X r u) (centerMap η Y r u) w).val -
      c.scalar (magneticCoeff H p ha X r) (magneticCoeff H p ha Y r) w •
        doubleWave M lim₀ scale₀ m₀ X Y t‖ ≤
      (2*C) * (r/u)^(2*Δ + D.gap) * ‖w‖ := by
  rw [doubleWave, ← ht, ← map_smul, ← map_sub]
  exact (realWave_norm_le M lim₀ t _).trans (centered_error H ha c k D hr hu w)

/-- The output need only be evaluated at a time later than both balls. -/
theorem wave_single_error (D : Cutoff scale₀) (hr : 0 < r) (hu : r ≤ u)
    (ht : u ≤ t/4) (f : Window η X r) (he : spinLp lim₀ f.val = f.val) :
    ‖realWave M lim₀ t (centerMap η X r u f).val -
      singleWave M lim₀ scale₀ X (evenCoeff H p ha X r f) t‖ ≤
      (r/u)^(2*Δ + D.gap) * ‖f‖ := by
  rw [← Exterior.wave_single M lim₀ conf₀ X (hr.trans_le hu) ht,
    ← evenMap_apply H p ha X r (hr.trans_le hu), ← map_sub]
  exact (realWave_norm_le M lim₀ t _).trans (D.evenMap_fixed_error H p ha X hr hu f he)

theorem left_slice_norm (w : JointWindow η X Y r) :
    ‖c.leftSlice (vacuumCoeff η Y r) w‖ ≤ Real.sqrt C * ‖w‖ := by
  apply ContinuousLinearMap.le_of_opNorm_le
  exact (c.leftSlice_norm _).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (vacuumCoeff_norm η Y r))

theorem right_slice_norm (w : JointWindow η X Y r) :
    ‖c.rightSlice (vacuumCoeff η X r) w‖ ≤ Real.sqrt C * ‖w‖ := by
  apply ContinuousLinearMap.le_of_opNorm_le
  exact (c.rightSlice_norm _).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (vacuumCoeff_norm η X r))

#check @wave_split
#print axioms wave_split
#check @wave_centered_error
#print axioms wave_centered_error
#check @wave_single_error
#print axioms wave_single_error
#check @left_slice_norm
#print axioms left_slice_norm
#check @right_slice_norm
#print axioms right_slice_norm

end StressTensor.IsingIII.EvenPair
end
