module

public import StressTensor.IsingIII.EvenPair.Rate
public import StressTensor.IsingIII.EvenPair.Truncate.Window
import Mathlib.Tactic.Linarith

/-! The actual untruncated plane windows give two centered local readings.
Their product is the physical multiplication graph on the vacuum. -/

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
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)
    {X Y : Plane.Place} {n : ℕ} {C t : ℝ}

local notation "η" => Probe.law μ p

def disc (X : Plane.Place) (n : ℕ) : Window η X (inputRadius n) := by
  refine ⟨F.limit hμ (Point.window X n), localSpace_mono _ ?_
    (Truncate.window_local hμ F hK X n)⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact (Shear.radius_bound _).trans_lt (by
    unfold inputRadius
    linarith only [hx, (HeatField.scale_mem n).1])

theorem disc_centered (X : Plane.Place) (n : ℕ) :
    vacuumCoeff η X (inputRadius n) (disc hμ F hK X n) = 0 := by
  rw [vacuumCoeff_apply]
  exact Truncate.window_mean hμ F hK X n

theorem disc_product (c : ComparisonAt η X Y (inputRadius n) C) :
    complexVector (c.pair (disc hμ F hK X n) (disc hμ F hK Y n)).val =
      (M.identification hμ (Point.pair M hμ F (Point.window X n) (Point.window Y n))).val := by
  have h₁ := Point.pair_first M hμ F (Point.window Y n)
  have h₂ := Point.pair_second M hμ F (Point.window X n) (Point.window Y n)
  rw [M.identification_vacuum] at h₁
  unfold Plane.Product at h₁ h₂
  apply Lp.ext
  refine (Complex.ofRealCLM.coeFn_compLp' _).trans ?_
  filter_upwards [c.pair_ae (disc hμ F hK X n) (disc hμ F hK Y n), h₁, h₂,
    Entropy.Planar.vacuum_ae Coupling.globalGerm (Probe.law μ p).toMeasure] with ω hw hx hy hv
  rw [hy,hx,hv,Complex.real_smul,Complex.real_smul,mul_one,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal hw

theorem disc_wave (c : ComparisonAt η X Y (inputRadius n) C) (ht : 0 ≤ t) :
    realWave M hμ t (c.pair (disc hμ F hK X n) (disc hμ F hK Y n)).val =
      (timeHeat R).T t (Point.pair M hμ F (Point.window X n) (Point.window Y n)) := by
  change wave M hμ t (complexVector _) = _
  rw [disc_product, wave_plane M hμ ht]

theorem disc_bound (C : ℝ) :
    ∃ B : ℝ, ∀ (X Y : Plane.Place) (n : ℕ) (c : ComparisonAt η X Y (inputRadius n) C),
      ‖c.pair (disc hμ F hK X n) (disc hμ F hK Y n)‖ ≤ B * readingBound K n := by
  obtain ⟨A,hA,ha⟩ := Truncate.window_bound hμ F hK
  refine ⟨Real.sqrt C * A^2, fun X Y n c => ?_⟩
  have hb (Z : Plane.Place) : ‖disc hμ F hK Z n‖ ≤ A * Plane.logHeight K (HeatField.scale n) := by
    refine (ha Z n).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  refine (c.pair_norm_le _ _).trans ?_
  rw [mul_assoc (Real.sqrt C)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (mul_le_mul (hb X) (hb Y) (norm_nonneg _) ((norm_nonneg _).trans (hb X))).trans ?_
  rw [← sq, mul_pow, readingBound]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

#check @disc
#print axioms disc
#check @disc_centered
#print axioms disc_centered
#check @disc_product
#print axioms disc_product
#check @disc_wave
#print axioms disc_wave
#check @disc_bound
#print axioms disc_bound

end StressTensor.IsingIII.EvenPair
end
