module

public import StressTensor.IsingIII.EvenPair.Disc
import Mathlib.Tactic.Linarith

/-! A centered product has no marginal terms. Hence its only possible
leading wave is the product of the two magnetic modes. -/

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

variable (F : Plane.Profile) {K : CorrelationKernel}
    (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

def discCoeff (X : Plane.Place) (n : ℕ) : ℝ :=
  magneticCoeff H p ha X (inputRadius n) (disc lim₀ F hK X n)

set_option maxHeartbeats 600000 in
theorem disc_error (D : Cutoff scale₀ Δ) (hxy : X ≠ Y) (ht : 0 < t)
    (n : ℕ) (hu : inputRadius n ≤ legRadius X Y t)
    (c : ComparisonAt η X Y (inputRadius n) C)
    (k : ComparisonAt η X Y (legRadius X Y t) C) :
    ‖(timeHeat R).T t (Point.pair M lim₀ F (Point.window X n) (Point.window Y n)) -
      (discCoeff H ha F hK X n * discCoeff H ha F hK Y n) • doubleWave M lim₀ scale₀ m₀ X Y t‖ ≤
      (2*C) * (inputRadius n/legRadius X Y t)^(2*Δ + D.gap) *
        ‖c.pair (disc lim₀ F hK X n) (disc lim₀ F hK Y n)‖ := by
  have hut : legRadius X Y t ≤ t/4 := min_le_left _ _
  have hus : legRadius X Y t < t := by linarith only [ht, hut]
  rw [← disc_wave M lim₀ F hK c ht.le, wave_split H M ha c k (scale_pos n) hu
    (legRadius_separated hxy t) hus, c.leftSlice_pair, c.rightSlice_pair, c.scalar_pair,
    disc_centered, disc_centered, zero_smul, zero_smul, zero_mul, zero_smul,
    map_zero, map_zero, Submodule.coe_zero, Submodule.coe_zero, map_zero,
    add_zero, add_zero, add_zero]
  have h := wave_centered_error H M ha c k D (scale_pos n) hu rfl
    (c.pair (disc lim₀ F hK X n) (disc lim₀ F hK Y n))
  rw [c.scalar_pair] at h
  exact h

#check @discCoeff
#print axioms discCoeff
#check @disc_error
#print axioms disc_error

end StressTensor.IsingIII.EvenPair
end
