module

public import UniqueCFT.Lattice.Roll.ForwardGuard
import Mathlib.Tactic.Linarith

/-! The two gate wings and the explicit half-annular bases differ
only along the common terminal circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy.Sweep.Curve

variable {η ρ : ℝ} {i : Bool} {U V : Set ℂ} {z : ℂ} (q : Twin η ρ U V)

theorem guard_disjoint (η ρ : ℝ) (i : Bool) :
    Disjoint (guardBase η ρ i) (guardRest η ρ i) := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hs : 0 < orient i (bent η z) := (hz.resolve_left fun h => ht.2 (subset_closure h)).2
  have hh : 0 < orient (!i) (bent η z) := ht.1.2
  rw [orient_not,neg_pos] at hh
  exact hs.not_ge hh.le

theorem outer_open (hu : IsOpen U) (hv : IsOpen V) (i : Bool) : IsOpen (outer U V i) := by
  cases i
  · exact hu
  exact hv

include q

theorem outer_disk (i : Bool) : Disjoint (outer U V i) (ball 0 1) := by
  cases i
  · exact q.left
  exact q.right

theorem outer_raw (i : Bool) : outer U V i ⊆ q.rail.wing i := by
  cases i
  · exact fun z hz => ⟨Or.inl (Or.inl hz),fun hj => disjoint_left.mp q.left hz
      (q.middle hj).1,q.valid.inlet z hz⟩
  exact fun z hz => ⟨Or.inl (Or.inr hz),fun hj => disjoint_left.mp q.right hz
      (q.middle hj).1,neg_pos.mpr (q.valid.outlet z hz)⟩

theorem band_raw (hz : z ∈ guardBand η ρ i) (hn : z ∉ joint η ρ) : z ∈ q.rail.wing i :=
  ⟨Or.inr ⟨hz.1.1,fun h => hz.1.2 (ball_subset_closedBall h.1)⟩,
    fun h => hn (q.joint_eq ▸ h),hz.2⟩

theorem rest_raw (i : Bool) : guardRest η ρ i ⊆ q.rail.wing (!i) :=
  fun _ hz => q.band_raw hz.1 (fun h => hz.2 (subset_closure h))

theorem guard_raw (i : Bool) : guardBase η ρ i ⊆ q.rail.wing i ∪ q.rail.joint := by
  intro z hz
  by_cases he : z ∈ joint η ρ
  · exact Or.inr (q.joint_eq.symm ▸ he)
  exact Or.inl (q.band_raw (hz.resolve_left he) he)

theorem wing_outside (hz : z ∈ q.rail.gate.inner.wing i) :
    z ∉ closedBall (0:ℂ) (1-ρ/2) := by
  have hs : closedBall (0:ℂ) (1-ρ/2) ⊆ (q.rail.gate.inner.wing i)ᶜ := by
    rw [← closure_ball _ (by linarith only [q.small] : 1-ρ/2 ≠ 0)]
    exact closure_minimal (fun _ hw ht => q.outside_inner
      (i := i) (interior_subset ht) hw) isOpen_interior.isClosed_compl
  exact fun he => hs he hz

theorem guard_in (i : Bool) : q.rail.gate.inner.joint ∪ q.rail.gate.inner.wing i ⊆
    guardBase η ρ i ∪ outer U V i := by
  rw [q.inner_joint]
  refine union_subset (subset_union_left.trans subset_union_left) ?_
  intro z hz
  have hm : z ∈ q.rail.wing i := interior_subset hz
  have he : z ∈ outer U V i ∪ (ball 0 1 \ hole η ρ) := by
    cases i
    · exact q.left_subset hz
    exact q.right_subset hz
  exact he.elim Or.inr fun hh => Or.inl (Or.inr ⟨⟨hh.1,q.wing_outside hz⟩,hm.2.2⟩)

theorem guard_seam (hu : IsOpen U) (hv : IsOpen V) (i : Bool) :
    CurveCover ((guardBase η ρ i ∪ outer U V i) \
      (q.rail.gate.inner.joint ∪ q.rail.gate.inner.wing i)) := by
  rw [q.inner_joint]
  apply (joint_curve η ρ).mono
  rintro z ⟨hz,hn⟩
  have ha : z ∉ joint η ρ := fun h => hn (Or.inl h)
  have hb : z ∈ guardBand η ρ i :=
    (hz.resolve_right fun h => hn (Or.inr
      (interior_maximal (q.outer_raw i) (outer_open hu hv i) h))).resolve_left ha
  refine ⟨by_contra fun h => hn (Or.inr ?_),fun h => ha (interior_subset h)⟩
  have hs : guardBand η ρ i \ closure (joint η ρ) ⊆ q.rail.wing i :=
    fun _ hh => q.band_raw hh.1 (fun hj => hh.2 (subset_closure hj))
  exact interior_maximal hs ((guardBand_open _ _ _).sdiff isClosed_closure) ⟨hb,h⟩

end UniqueCFT.Geometry.Roll.Twin
end
