module

public import StressTensor.IsingIII.EvenPair.Rate
import Mathlib.Tactic.Choose

/-! Choose all coefficients before taking a heat time. On every fixed
positive time slice the resulting error converges to zero. -/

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

variable {K : CorrelationKernel} {B : ℝ}

set_option maxHeartbeats 1000000 in
theorem real_coefficients (hK : RepresentsSeparatedMoments η K)
    (hxy : X ≠ Y) (W : ℕ → Ambient η)
    (hW : ∀ᶠ n in atTop, W n ∈ JointWindow η X Y (inputRadius n) ∧
      spinLp lim₀ (W n) = W n ∧ ‖W n‖ ≤ B * readingBound K n) :
    ∃ (α : ℕ → ℝ) (β γ : ℕ → level scale₀ (2*Δ)) (δ : ℕ → ℝ),
      ∀ t : ℝ, 0 < t → Tendsto (fun n => realWave M lim₀ t (W n) -
        (α n • doubleWave M lim₀ scale₀ m₀ X Y t + singleWave M lim₀ scale₀ X (β n) t +
          singleWave M lim₀ scale₀ Y (γ n) t + δ n • GNS.vacuum R)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hcomp⟩ := exists_comparisonAt lim₀ hxy
  obtain ⟨D⟩ := exists_cutoff_at lim₀ conf₀ Δ
  obtain ⟨E⟩ := exists_cutoff lim₀ conf₀
  let good (n : ℕ) := W n ∈ JointWindow η X Y (inputRadius n) ∧
    spinLp lim₀ (W n) = W n ∧ ‖W n‖ ≤ B * readingBound K n ∧ inputRadius n ≤ dist X Y / 8
  have hg : ∀ᶠ n in atTop, good n := by
    filter_upwards [hW, scale_tendsto.eventually_le_const
      (div_pos (dist_pos.mpr hxy) (show (0:ℝ) < 8 by norm_num))] with n hn hr
    exact ⟨hn.1,hn.2.1,hn.2.2,hr⟩
  have hex : ∀ n, ∃ (α : ℝ) (β γ : level scale₀ (2*Δ)) (δ : ℝ),
      good n → ∀ t : ℝ, 0 < t → inputRadius n ≤ legRadius X Y t →
        ‖realWave M lim₀ t (W n) -
          (α • doubleWave M lim₀ scale₀ m₀ X Y t + singleWave M lim₀ scale₀ X β t +
            singleWave M lim₀ scale₀ Y γ t + δ • GNS.vacuum R)‖ ≤
        shellError Δ D.gap E.gap C (inputRadius n) (legRadius X Y t) * (B * readingBound K n) := by
    intro n
    by_cases hn : good n
    · let w : JointWindow η X Y (inputRadius n) := ⟨W n, hn.1⟩
      have c := hcomp _ hn.2.2.2
      refine ⟨c.scalar (magneticCoeff H p ha X _) (magneticCoeff H p ha Y _) w,
        evenCoeff H p ha X _ (c.leftSlice (vacuumCoeff η Y _) w),
        evenCoeff H p ha Y _ (c.rightSlice (vacuumCoeff η X _) w),
        c.scalar (vacuumCoeff η X _) (vacuumCoeff η Y _) w, ?_⟩
      intro _ t ht hu
      have k := hcomp (legRadius X Y t) (min_le_right _ _)
      exact (wave_estimate H M ha D E hxy (scale_pos n) ht hu c k w hn.2.1).trans
        (mul_le_mul_of_nonneg_left hn.2.2.1
          (shellError_nonneg hC (scale_pos n) (legRadius_pos hxy ht)))
    · exact ⟨0, 0, 0, 0, fun h => (hn h).elim⟩
  choose α β γ δ hs using hex
  refine ⟨α, β, γ, δ, fun t ht => tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hu := legRadius_pos hxy ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (shellError_decay H ha hK hu D.positive E.positive C B)
  filter_upwards [hg, scale_tendsto.eventually_le_const hu] with n hn hr
  exact hs n hn t ht hr

#check @real_coefficients
#print axioms real_coefficients

end StressTensor.IsingIII.EvenPair
end
