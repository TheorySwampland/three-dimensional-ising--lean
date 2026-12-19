module

public import StressTensor.IsingIII.EvenPair.Exterior.Basic
public import StressTensor.IsingIII.EvenPair.Tensor.Basic
public import StressTensor.IsingIII.EvenPair.Radial.Input
import StressTensor.Shear.Matrix.Continuous
import Mathlib.Tactic.Linarith

/-! One comparison constant suffices at all scales used to separate a
pair of fixed magnetic points. The input and output neighborhoods may
then shrink independently. -/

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

abbrev regionAt (X : Plane.Place) (r : ℝ) := insideAt (Plane.join 0 X) r

abbrev JointWindow (μ : FieldLaw) (X Y : Plane.Place) (r : ℝ) :=
  localSpace μ (regionAt X r ∪ regionAt Y r)

abbrev ComparisonAt (μ : FieldLaw) (X Y : Plane.Place) (r C : ℝ) :=
  Comparison μ (regionAt X r) (regionAt Y r) C

theorem open_regionAt (X : Plane.Place) (r : ℝ) : IsOpen (regionAt X r) :=
  isOpen_lt (Shear.Element.radius_continuous.comp (continuous_id.sub continuous_const))
    continuous_const

theorem regionAt_subset (X : Plane.Place) (r : ℝ) :
    regionAt X r ⊆ Metric.ball (Plane.join 0 X) r := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_euclidean_radius _).trans_lt hx

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {X Y : Plane.Place} {t : ℝ}

theorem exists_comparisonAt (hμ : IsSubsequentialScalingLimit ν p a μ) (hxy : X ≠ Y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, r ≤ dist X Y / 8 → ComparisonAt μ X Y r C := by
  let u := dist X Y / 8
  have hp := dist_pos.mpr hxy
  have hs : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ regionAt X u, ∀ y ∈ regionAt Y u, d ≤ dist x y := by
    refine ⟨dist X Y / 2, half_pos hp, ?_⟩
    intro x hx y hy
    have h₁ := Metric.mem_ball.mp (regionAt_subset _ _ hx)
    rw [dist_comm] at h₁
    have h₂ := Metric.mem_ball.mp (regionAt_subset _ _ hy)
    have h₃ := Plane.foot_le (Plane.join 0 X - Plane.join 0 Y)
    rw [Plane.foot_sub, Plane.foot_join, Plane.foot_join, ← dist_eq_norm, ← dist_eq_norm] at h₃
    unfold u at h₁ h₂
    linarith only [hp, h₁, h₂, h₃, dist_triangle (Plane.join 0 X) x y,
      dist_triangle (Plane.join 0 X) y (Plane.join 0 Y)]
  obtain ⟨C,hc⟩ := Tensor.exists_comparison hμ (open_regionAt X u) (open_regionAt Y u)
    (Metric.isBounded_ball.subset (regionAt_subset X u)) hs
  exact ⟨C, hc.one_le, fun r hr => hc.restrict (open_regionAt X r) (open_regionAt Y r)
    (Exterior.inside_mono X hr) (Exterior.inside_mono Y hr)⟩

theorem legRadius_pos (hxy : X ≠ Y) (ht : 0 < t) : 0 < legRadius X Y t := by
  have hp := dist_pos.mpr hxy
  exact lt_min (by linarith) (by linarith)

theorem legRadius_separated (hxy : X ≠ Y) (t : ℝ) :
    4 * legRadius X Y t < dist X Y := by
  unfold legRadius
  linarith only [dist_pos.mpr hxy, min_le_right (t/4) (dist X Y / 8)]

theorem scale_pos (n : ℕ) : 0 < 128 * HeatField.scale n :=
  mul_pos (by norm_num) (HeatField.scale_mem n).1

theorem scale_tendsto : Tendsto (fun n => 128 * HeatField.scale n) atTop (𝓝 0) := by
  simpa only [mul_zero] using HeatField.scale_tendsto.const_mul (128 : ℝ)

#check @regionAt
#print axioms regionAt
#check @JointWindow
#print axioms JointWindow
#check @ComparisonAt
#print axioms ComparisonAt
#check @open_regionAt
#print axioms open_regionAt
#check @regionAt_subset
#print axioms regionAt_subset
#check @exists_comparisonAt
#print axioms exists_comparisonAt
#check @legRadius_pos
#print axioms legRadius_pos
#check @legRadius_separated
#print axioms legRadius_separated
#check @scale_pos
#print axioms scale_pos
#check @scale_tendsto
#print axioms scale_tendsto

end StressTensor.IsingIII.EvenPair
end
