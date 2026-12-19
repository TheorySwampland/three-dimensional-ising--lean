module

public import StressTensor.IsingIII.EvenPair.Approximation
public import StressTensor.IsingIII.EvenPair.Lift.Decay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The disc cutoff contributes at most two logarithms on top of the
two-point power. A positive gap on either leg absorbs this loss. -/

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

abbrev inputRadius (n : ℕ) : ℝ := 128 * HeatField.scale n

def readingBound (K : CorrelationKernel) (n : ℕ) : ℝ :=
  Plane.logHeight K (HeatField.scale n)^2 + 1

theorem readingBound_nonneg (K : CorrelationKernel) (n : ℕ) : 0 ≤ readingBound K n := by
  unfold readingBound
  positivity

variable {K : CorrelationKernel} {d e : ℝ}
include H ha

theorem shellError_decay (hK : RepresentsSeparatedMoments η K)
    (hu : 0 < u) (hd : 0 < d) (he : 0 < e) (C B : ℝ) :
    Tendsto (fun n => shellError Δ d e C (inputRadius n) u * (B * readingBound K n))
      atTop (𝓝 0) := by
  have h₁ := (logHeight_decay H p ha hK hu hd).const_mul ((2*C)*B)
  have h₂ := (logHeight_decay H p ha hK hu he).const_mul (Real.sqrt C * B)
  have h := (h₁.add h₂).add h₂
  rw [mul_zero, mul_zero, add_zero, add_zero] at h
  refine h.congr fun n => ?_
  unfold shellError inputRadius readingBound
  ring

theorem pairError_decay (hK : RepresentsSeparatedMoments η K)
    (hu : 0 < u) (hd : 0 < d) (C B : ℝ) :
    Tendsto (fun n => (2*C) * (inputRadius n/u)^(2*Δ + d) * (B * readingBound K n))
      atTop (𝓝 0) := by
  have h := (logHeight_decay H p ha hK hu hd).const_mul ((2*C)*B)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold inputRadius readingBound
  ring

#check @inputRadius
#print axioms inputRadius
#check @readingBound
#print axioms readingBound
#check @readingBound_nonneg
#print axioms readingBound_nonneg
#check @shellError_decay
#print axioms shellError_decay
#check @pairError_decay
#print axioms pairError_decay

end StressTensor.IsingIII.EvenPair
end
