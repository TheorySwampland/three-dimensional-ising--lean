module

public import StressTensor.IsingIII.PlanePair.Shift.Trial
public import StressTensor.IsingIII.PlanePair.Local.Main

/-! # Well separated plane supports along a spatial ray -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

open Metric

/-- A spatial ray in the horizontal plane. -/
def far (r : ℝ) : Plane.Place := ![r,0]

theorem far_planar (r : ℝ) : Plane.planar (far r) = (r : ℂ) := by
  simp [Plane.planar, far]

theorem far_limit :
    Tendsto (fun r : ℝ => ∑ j : Fin 2, (Plane.join 0 (far r) j.succ)^2) atTop atTop := by
  simp [Fin.sum_univ_two, far]

/-- The two supports fit into two disks of a fixed common radius.
The distance of their centers can be made arbitrarily large. -/
theorem far_disks (u v : Plane.trials) :
    ∃ b : ℝ, 0 < b ∧ Plane.region u ⊆ ball 0 b ∧
      ∀ r : ℝ, Plane.region (Plane.moveTrial (far r) v) ⊆ ball (r : ℂ) b := by
  obtain ⟨b,hb⟩ := ((Plane.compact_region u).union (Plane.compact_region v)).isBounded.subset_ball
    (0 : ℂ)
  let c := max b 1
  have hd : Plane.region u ∪ Plane.region v ⊆ ball 0 c :=
    hb.trans (ball_subset_ball (le_max_left _ _))
  refine ⟨c,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun _ hx => hd (Or.inl hx), ?_⟩
  intro r z hz
  obtain ⟨w,hw,rfl⟩ := region_moveTrial (far r) v hz
  rw [far_planar, mem_ball, dist_eq_norm, add_sub_cancel_right]
  simpa only [mem_ball, dist_zero_right] using hd (Or.inr hw)

theorem far_separated (u v : Plane.trials) :
    ∀ᶠ r : ℝ in atTop, EvenPair.Separated u (Plane.moveTrial (far r) v) := by
  obtain ⟨b,hb,hu,hv⟩ := far_disks u v
  filter_upwards [eventually_gt_atTop (b + b)] with r hr
  refine ⟨0,r,b,b,hb,hb,?_,hu,hv r⟩
  rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs]
  exact hr.trans_le (le_abs_self _)

theorem far_commute (t s : ℝ) (u v : Plane.trials) (n m : ℕ) :
    ∀ᶠ r : ℝ in atTop, Commute (timeCut M hμ t u n)
      (timeCut M hμ s (Plane.moveTrial (far r) v) m) := by
  obtain ⟨b,hb,hu,hv⟩ := far_disks u v
  filter_upwards [eventually_gt_atTop (|t-s| + 15*b)] with r hr
  apply commute_distant M hμ t s u _ n m hb hu (hv r)
  rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs]
  exact hr.trans_le (le_abs_self _)

end StressTensor.IsingIII.PlanePair
