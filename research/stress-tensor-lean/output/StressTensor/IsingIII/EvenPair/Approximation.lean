module

public import StressTensor.IsingIII.EvenPair.Terms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform approximation of a spin-even joint reading. The input supplies
all four coefficients, while the observation time only sets the outer radius. -/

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

theorem norm_three {E : Type*} [NormedAddCommGroup E]
    {x y z x' y' z' : E} (v : E) {A B D : ℝ}
    (hx : ‖x - x'‖ ≤ A) (hy : ‖y - y'‖ ≤ B) (hz : ‖z - z'‖ ≤ D) :
    ‖x + y + z + v - (x' + y' + z' + v)‖ ≤ A + B + D := by
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, add_sub_add_comm x y x' y']
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hz)

def shellError (Δ d e C r u : ℝ) : ℝ :=
  (2*C) * (r/u)^(2*Δ + d) + (r/u)^(2*Δ + e) * Real.sqrt C +
    (r/u)^(2*Δ + e) * Real.sqrt C

theorem shellError_nonneg {d e : ℝ} (hC : 1 ≤ C) (hr : 0 < r) (hu : 0 < u) :
    0 ≤ shellError Δ d e C r u := by
  unfold shellError
  positivity

set_option maxHeartbeats 800000 in
theorem wave_estimate (D : Cutoff scale₀ Δ) (E : Cutoff scale₀)
    (hxy : X ≠ Y) (hr : 0 < r) (ht : 0 < t) (hu : r ≤ legRadius X Y t)
    (c : ComparisonAt η X Y r C) (k : ComparisonAt η X Y (legRadius X Y t) C)
    (w : JointWindow η X Y r) (he : spinLp lim₀ w.val = w.val) :
    ‖realWave M lim₀ t w.val -
      (c.scalar (magneticCoeff H p ha X r) (magneticCoeff H p ha Y r) w •
          doubleWave M lim₀ scale₀ m₀ X Y t +
        singleWave M lim₀ scale₀ X (evenCoeff H p ha X r (c.leftSlice (vacuumCoeff η Y r) w)) t +
        singleWave M lim₀ scale₀ Y (evenCoeff H p ha Y r (c.rightSlice (vacuumCoeff η X r) w)) t +
        c.scalar (vacuumCoeff η X r) (vacuumCoeff η Y r) w • GNS.vacuum R)‖ ≤
      shellError Δ D.gap E.gap C r (legRadius X Y t) * ‖w‖ := by
  have hut : legRadius X Y t ≤ t/4 := min_le_left _ _
  have hus : legRadius X Y t < t := by linarith only [ht, hut]
  have hn := Real.rpow_nonneg (div_pos hr (legRadius_pos hxy ht)).le (2*Δ + E.gap)
  rw [wave_split H M ha c k hr hu (legRadius_separated hxy t) hus w,
    shellError, add_mul, add_mul, mul_assoc _ (Real.sqrt C)]
  refine norm_three _ (wave_centered_error H M ha c k D hr hu rfl w) ?_ ?_
  · exact (wave_single_error H M ha E hr hu hut _ (left_even lim₀ c he)).trans
      (mul_le_mul_of_nonneg_left (left_slice_norm c w) hn)
  · exact (wave_single_error H M ha E hr hu hut _ (right_even lim₀ c he)).trans
      (mul_le_mul_of_nonneg_left (right_slice_norm c w) hn)

#check @norm_three
#print axioms norm_three
#check @shellError
#print axioms shellError
#check @shellError_nonneg
#print axioms shellError_nonneg
#check @wave_estimate
#print axioms wave_estimate

end StressTensor.IsingIII.EvenPair
end
