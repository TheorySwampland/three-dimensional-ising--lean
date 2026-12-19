module

public import StressTensor.IsingIII.EvenPair.DiscEstimate
public import StressTensor.IsingIII.EvenPair.Point.Main
public import StressTensor.IsingIII.EvenPair.Finite.Limit
import Mathlib.Tactic.Positivity

/-! Identify the actual two-point limit, up to a single real scalar, with
the double magnetic wave. This does not require any normalization of a
point insertion, nor convergence of the approximating coefficients. -/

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

set_option maxHeartbeats 600000 in
theorem disc_limit (hxy : X ≠ Y) (ht : 0 < t) :
    Tendsto (fun n => (discCoeff H ha F hK X n * discCoeff H ha F hK Y n) •
      doubleWave M lim₀ scale₀ m₀ X Y t) atTop (𝓝 (Point.point M lim₀ F t X Y)) := by
  obtain ⟨C,hC,hcomp⟩ := exists_comparisonAt lim₀ hxy
  obtain ⟨D⟩ := exists_cutoff_at lim₀ conf₀ Δ
  obtain ⟨B,hB⟩ := disc_bound lim₀ F hK C
  have hu := legRadius_pos hxy ht
  have h : Tendsto (fun n => (timeHeat R).T t
      (Point.pair M lim₀ F (Point.window X n) (Point.window Y n)) -
      (discCoeff H ha F hK X n * discCoeff H ha F hK Y n) •
        doubleWave M lim₀ scale₀ m₀ X Y t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (pairError_decay H ha hK hu D.positive C B))
    filter_upwards [scale_tendsto.eventually_le_const hu] with n hn
    have hsep : legRadius X Y t ≤ dist X Y / 8 := min_le_right _ _
    have c := hcomp (inputRadius n) (hn.trans hsep)
    have k := hcomp _ hsep
    refine (disc_error H M ha F hK D hxy ht n hn c k).trans
      (mul_le_mul_of_nonneg_left (hB X Y n c) ?_)
    have hp : 0 < inputRadius n := scale_pos n
    positivity
  have hl := (Point.point_limit M lim₀ F ht hxy).sub h
  rw [sub_zero] at hl
  exact hl.congr fun _ => sub_sub_cancel _ _

theorem scalar_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z V : ℝ → E) (b : ℕ → ℝ)
    (ht : ∀ t, 0 < t → Tendsto (fun n => b n • Z t) atTop (𝓝 (V t))) :
    ∃ c : ℝ, ∀ t, 0 < t → V t = c • Z t := by
  let A : ℝ →ₗ[ℝ] (ℝ → E) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight Z
  obtain ⟨c,hc⟩ := Finite.closed_range A V b ht
  exact ⟨c, fun t h => (hc t h).symm⟩

include hK in
theorem point_scalar (hxy : X ≠ Y) :
    ∃ b : ℝ, ∀ t : ℝ, 0 < t →
      Point.point M lim₀ F t X Y = b • doubleWave M lim₀ scale₀ m₀ X Y t :=
  scalar_family (doubleWave M lim₀ scale₀ m₀ X Y) (fun t => Point.point M lim₀ F t X Y)
    (fun n => discCoeff H ha F hK X n * discCoeff H ha F hK Y n)
    (fun _ ht => disc_limit H M ha F hK hxy ht)

#check @disc_limit
#print axioms disc_limit
#check @scalar_family
#print axioms scalar_family
#check @point_scalar
#print axioms point_scalar

end StressTensor.IsingIII.EvenPair
end
