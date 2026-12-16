module

public import UniqueCFT.Lattice.Roll.ForwardBand
import Mathlib.Tactic.Linarith

/-! After stripping off the original moving wing, the first side of
the opening is the corresponding half-annulus up to the circles of
the two terminal disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Real Narrow Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

variable {η ρ : ℝ} {U V : Set ℂ} {i : Bool} {z : ℂ} (p : Twin η ρ U V)

def sideSet (p : Twin η ρ U V) :=
  p.rail.gate.inner.joint ∪ (p.rail.gate.inner.wing false \ closure U)

include p

theorem inner_joint : p.rail.gate.inner.joint = joint η ρ := by
  have hh : p.rail.gate.inner.base = p.rail.base := by
    funext k
    exact (port_open η ρ (ray k)).interior_eq
  rw [Gate.joint,hh]
  exact p.joint_eq

theorem wing_bound (i : Bool) : Bornology.IsBounded (p.rail.gate.inner.wing i) := by
  apply (isBounded_closedBall (x := (0:ℂ)) (r := 20)).subset
  intro z hz
  have hm : z ∈ p.rail.wing i := interior_subset hz
  exact mem_closedBall_zero_iff.mpr (p.valid.support_le hm.1)

theorem left_subset (hz : z ∈ p.rail.gate.inner.wing false) :
    z ∈ U ∪ (ball 0 1 \ hole η ρ) := by
  have hm : z ∈ p.rail.wing false := interior_subset hz
  rcases hm.1 with (h|h)|h
  · exact Or.inl h
  · have hh : 0 < bent η z := hm.2.2
    exact False.elim (by linarith only [hh,(p.second _ h).1,p.pos])
  exact Or.inr h

theorem right_subset (hz : z ∈ p.rail.gate.inner.wing true) :
    z ∈ V ∪ (ball 0 1 \ hole η ρ) := by
  have hm : z ∈ p.rail.wing true := interior_subset hz
  rcases hm.1 with (h|h)|h
  · have hh : 0 < -bent η z := hm.2.2
    exact False.elim (by linarith only [hh,(p.first _ h).1,p.pos])
  · exact Or.inl h
  exact Or.inr h

theorem outside_inner (hz : z ∈ p.rail.wing i) : z ∉ ball (0:ℂ) (1-ρ/2) := by
  intro he
  have hh := ball_subset_ball (show 1-ρ/2 ≤ 1 by linarith only [p.pos]) he
  rcases hz.1 with (h|h)|h
  · exact disjoint_left.mp p.left h hh
  · exact disjoint_left.mp p.right h hh
  exact h.2 ⟨he,fun hj => hz.2.1 (p.joint_eq.symm ▸ hj)⟩

theorem side_inside : p.sideSet ⊆ halfDisk η ρ := by
  rw [sideSet,p.inner_joint]
  refine union_subset subset_union_left ?_
  rintro z ⟨hz,hn⟩
  have he := (p.left_subset hz).resolve_left (fun h => hn (subset_closure h))
  have hm : z ∈ p.rail.wing false := interior_subset hz
  have hs : closedBall (0:ℂ) (1-ρ/2) ⊆ (p.rail.gate.inner.wing false)ᶜ := by
    rw [← closure_ball _ (by linarith only [p.small] : 1-ρ/2 ≠ 0)]
    exact closure_minimal (fun _ hw ht => p.outside_inner
      (i := false) (interior_subset ht) hw) isOpen_interior.isClosed_compl
  exact Or.inr ⟨⟨he.1,fun hh => hs hh hz⟩,hm.2.2⟩

theorem side_open : IsOpen p.sideSet := by
  rw [sideSet,p.inner_joint]
  exact (joint_open _ _).union (isOpen_interior.sdiff isClosed_closure)

theorem side_seam : CurveCover (halfDisk η ρ \ p.sideSet) := by
  rw [sideSet,p.inner_joint]
  apply (joint_curve η ρ).mono
  rintro z ⟨hz,hn⟩
  have he := hz.resolve_left (fun h => hn (Or.inl h))
  refine ⟨by_contra fun hh => hn (Or.inr ⟨?_,?_⟩),
    fun hi => hn (Or.inl (interior_subset hi))⟩
  · have hs : ringBand η ρ \ closure (joint η ρ) ⊆ p.rail.wing false := by
      rintro w ⟨hw,hm⟩
      exact ⟨Or.inr ⟨hw.1.1,fun h => hw.1.2 (ball_subset_closedBall h.1)⟩,
        fun h => hm (subset_closure (p.joint_eq ▸ h)),hw.2⟩
    exact interior_maximal hs ((band_open _ _).sdiff isClosed_closure) ⟨he,hh⟩
  have hs : closure U ⊆ (ball (0:ℂ) 1)ᶜ :=
    closure_minimal (disjoint_left.mp p.left) isOpen_ball.isClosed_compl
  exact fun h => hs h he.1.1

end UniqueCFT.Geometry.Roll.Twin
end
