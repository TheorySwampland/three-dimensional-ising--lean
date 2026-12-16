module

public import UniqueCFT.Lattice.Loop.ContactAllowance
import Mathlib.Tactic.Linarith

/-!
The first cut may use shorter inner wings. The intervening geometry,
including the classical records and the opening of the condition, is
unchanged. At either cut the guard is covered by the shortened wings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve

variable (p : Board) {z w : ℂ} {o i : Bool}

/-- A point near a retained component at the smaller radius cannot
belong to the other ray or to a component at the larger radius. -/
theorem inner_point (hz : z ∈ p.rail.keep i)
    (hw : w ∈ innerPiece p.m p.L p.ρ o i) (hd : dist w z < 2*p.δ) :
    z ∈ p.E ∧ p.innerBand o z := by
  obtain ⟨he,_,_,_,_,o',_,hr⟩ := p.keep_shape hz
  have hy := abs_lt.mp hw.2.2
  have hx := abs_lt.mp ((height_dist p.m o w z).trans_lt hd)
  have h₁ : 0 < height p.m o z := by linarith only [hy.1,hx.2,p.thin,p.small_inner,p.pos]
  have h₂ : 0 < height p.m o' z := by
    rcases hr with hr|hr
    · linarith only [hr,p.small_outer,p.pos]
    linarith only [(abs_lt.mp hr.1).1,p.small_inner,p.pos]
  have ht : o' = o := by
    by_contra hn
    have hh : o' = !o := by cases o <;> cases o' <;> simp_all
    rw [hh,height,orient_not] at h₂
    exact (neg_pos.mp h₂).not_ge h₁.le
  subst o'
  refine ⟨he,hr.resolve_left ?_⟩
  intro ha
  linarith only [ha,hy.2,hx.1,p.thin,p.step,p.tiny]

theorem shorten {i : Bool} (hw : w ∈ p.rail.ends i)
    (hf : ∀ o, w ∈ innerPiece p.m p.L p.ρ o i → w ∈ tightPiece p.m p.L p.ρ o i) :
    w ∈ p.tightRail.ends i := by
  obtain ⟨k,hk,hu⟩ := mem_iUnion₂.mp hw
  refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
  change w ∈ p.piece i k at hu
  change w ∈ p.refined i k
  unfold piece at hu
  unfold refined
  by_cases h : inward k = true
  · rw [ite_eq_left h] at hu ⊢
    exact hf _ hu
  rw [ite_eq_right h] at hu ⊢
  exact hu

theorem refined_keep (i : Bool) :
    p.tightRail.keep i ⊆ p.tightRail.ends i ∪ p.tightRail.seam := by
  intro z hz
  refine (p.keep_ends i hz).imp_left fun he => p.shorten he ?_
  intro o ho
  obtain ⟨ht,hi⟩ := p.inner_point hz ho (by rw [dist_self]; exact mul_pos two_pos p.positive)
  exact p.inner_tight ht hi ho

theorem refined_guard (i : Bool) :
    thickening (2*p.tightRail.δ) (p.tightRail.cut i) ⊆
      p.tightRail.ends i ∪ p.tightRail.seam := by
  intro w hw
  refine Or.inl (p.shorten (p.cut_ends i hw) ?_)
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
  intro o ho
  obtain ⟨ht,hi⟩ := p.inner_point hz.1 ho hd
  apply p.guard_tight ht hi hd _ ho
  have hf : 5*p.ρ/4 ≤ orient i (side p.m z) := hz.2
  have hh : orient i (side p.m z) - orient i (side p.m w) ≤ dist z w :=
    p.rail.coord_le i z w
  change dist w z < 2*p.δ at hd
  linarith only [hf,hh,hd,p.thin,p.pos,dist_comm z w]

theorem tight_valid : p.tightRail.Valid := by
  have h := p.valid
  exact ⟨h.bound,h.inlet,h.outlet,h.left,h.right,h.hole,h.deep,h.middle,h.narrow,h.axis,
    p.refined_keep,p.refined_guard,
    h.ends.mono (p.refined_collect _ _) (p.refined_collect _ _),p.refined_groups⟩

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
