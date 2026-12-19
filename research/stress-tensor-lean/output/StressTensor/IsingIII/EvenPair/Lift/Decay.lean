module

public import StressTensor.Probe.Law
public import UniqueCFT.Conformal.Magnetic.TraceCutoff
import UniqueCFT.Conformal.Magnetic.HeatError
import UniqueCFT.Lattice.TwoPoint.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The magnetic two-point power cancels the leading exponent of the
squared cutoff. Every strictly positive excess power absorbs the two
remaining logarithmic factors. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenPair

open Filter UniqueCFT UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {z : ℝ → NormalizationFactor} {Δ : ℝ} {a : ℕ → ℝ} {K : CorrelationKernel}

theorem logHeight_decay (H : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)
    {u ζ : ℝ} (hu : 0 < u) (hζ : 0 < ζ) :
    Tendsto (fun n => ((128 * HeatField.scale n)/u) ^ (2*Δ + ζ) *
      (Plane.logHeight K (HeatField.scale n)^2 + 1)) atTop (𝓝 0) := by
  have hμ := (Probe.full H p).isSubsequentialScalingLimit ha
  have hΔ := Probe.dimension_pos H
  have hd : 0 < 2*Δ + ζ := by positivity
  have ht : Tendsto HeatField.scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨HeatField.scale_tendsto,
      Eventually.of_forall fun n => (HeatField.scale_mem n).1⟩
  have hl := ((UniqueCFT.Magnetic.power_log_limit (half_pos hζ)).comp ht).pow 2
  have hp := HeatField.scale_tendsto.rpow_const (p := 2*Δ + ζ) (Or.inr hd.le)
  have hw := (((hl.mul_const (radial K 1)).add hp).const_mul ((128/u) ^ (2*Δ + ζ)))
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, Real.zero_rpow hd.ne', zero_add, mul_zero] at hw
  refine hw.congr fun n => ?_
  have hr := (HeatField.scale_mem n).1
  have he : (HeatField.scale n ^ (ζ/2))^2 =
      HeatField.scale n ^ (2*Δ + ζ) * HeatField.scale n ^ (-2*Δ) := by
    rw [sq, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [Plane.logHeight, mul_pow, he, mul_pow, Real.sq_sqrt (TwoPoint.radial_pos hμ hK hr).le,
    TwoPoint.radial_power hμ (Probe.scale H p) hK hr,
    show 128 * HeatField.scale n / u = (128/u) * HeatField.scale n by ring,
    Real.mul_rpow (by positivity : 0 ≤ 128/u) hr.le]
  ring

#check @logHeight_decay
#print axioms logHeight_decay

end StressTensor.IsingIII.EvenPair
