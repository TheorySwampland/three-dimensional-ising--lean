module

public import StressTensor.IsingIII.EvenPair.Point.Basic
public import UniqueCFT.Conformal.Radial.Space
import StressTensor.IsingIII.Generation.Parity.Cut
import UniqueCFT.Lattice.Transfer.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translated magnetic windows belong to the actual planar and bulk
local records. Their mean vanishes and the norm estimate is uniform
over the centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open Filter MeasureTheory Metric UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le
open UniqueCFT.Coupling

theorem window_support (X : Plane.Place) (n : ℕ) :
    Plane.region (Point.window X n) ⊆ closedBall (Plane.planar X) (2 * HeatField.scale n) := by
  rintro _ ⟨x, hx, rfl⟩
  have ht : (Point.window X n).val = (Plane.pointTrial n).val ∘ (Homeomorph.subRight X) := rfl
  rw [ht, tsupport_comp_eq_preimage] at hx
  have he : Plane.planar (x - X) = Plane.planar x - Plane.planar X := by
    simp only [Plane.planar, Pi.sub_apply, Complex.ofReal_sub]
    ring
  have hp := (Plane.pointTrial_unit n).region_subset ⟨x - X, hx, rfl⟩
  rwa [mem_closedBall, dist_zero_right, he, ← dist_eq_norm, ← mem_closedBall] at hp

theorem window_region (X : Plane.Place) (n : ℕ) :
    Plane.region (Point.window X n) ⊆ ball (Plane.planar X) (3 * HeatField.scale n) :=
  (window_support X n).trans (closedBall_subset_ball (by linarith [(HeatField.scale_mem n).1]))

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

include hK

theorem window_local (X : Plane.Place) (n : ℕ) :
    F.limit hμ (Point.window X n) ∈ Radial.localSpace (Probe.law μ p)
      (ball (Plane.join 0 X) (3 * HeatField.scale n)) := by
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp
    ((F.regular_radial hμ hK).limit_local (Point.window X n))
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hm.mono ((localGerm_le_planeGerm _).trans
      ((planeGerm_le_localField _ (HeatField.scale_mem n).1).trans (localField_mono ?_))))
  intro x hx
  obtain ⟨_, ⟨z,hz,rfl⟩, hd⟩ := mem_thickening_iff.mp hx
  have hp : dist (planeLift z) (planeLift (Plane.planar X)) ≤ 2 * HeatField.scale n :=
    (Narrow.Germ.lift_distance _ _).trans (mem_closedBall.mp (window_support X n hz))
  rw [Plane.lift_planar] at hp
  exact mem_ball.mpr ((dist_triangle _ (planeLift z) _).trans_lt
    ((add_lt_add_of_lt_of_le hd hp).trans_eq (by ring)))

theorem window_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Plane.Place) (n : ℕ),
      ‖F.limit hμ (Point.window X n)‖ ≤ C * Real.sqrt (radial K (HeatField.scale n)) := by
  obtain ⟨C,hC,h⟩ := F.standardTrial_bound hμ hK
  refine ⟨C,hC,fun X n => ?_⟩
  rw [Point.window, F.limit_move hμ hK, LinearIsometry.norm_map]
  exact h _ (HeatField.scale_mem n).1

theorem window_mean (X : Plane.Place) (n : ℕ) :
    (∫ ω, F.limit hμ (Point.window X n) ω ∂(Probe.law μ p).toMeasure) = 0 := by
  have hp := Radial.neg_preserving hμ
  have hi := integral_map hp.measurable.aemeasurable (f := F.limit hμ (Point.window X n))
    (by rw [hp.map_eq]; exact (Lp.memLp _).aestronglyMeasurable)
  rw [hp.map_eq, integral_congr_ae
    (Generation.Parity.negate_limit_ae hμ (F.regular_radial hμ hK) (Point.window X n)),
    integral_neg] at hi
  linarith

#check @window_support
#print axioms window_support
#check @window_region
#print axioms window_region
#check @window_local
#print axioms window_local
#check @window_bound
#print axioms window_bound
#check @window_mean
#print axioms window_mean

end StressTensor.IsingIII.EvenPair.Truncate
end
