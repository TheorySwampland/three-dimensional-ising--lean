module

public import UniqueCFT.Lattice.Loop.Splice.Cut
import Mathlib.Tactic.Linarith

/-! The transverse buffer lies strictly inside the two straight
rectangles, even at the station where both genuine arcs meet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Aperture

open Set Metric Anchor Curve

variable {g : Bend} {r b L ρ δ : ℝ} {z : ℂ} {i j : Bool}
    (h : Aperture g r b L ρ δ)

theorem on_axis (hz : z ∈ h.plan.B \ h.plan.hole) (hx : h.plan.x z = 0) :
    z ∈ h.plan.joint ∪ h.plan.seam := by
  by_cases hj : z ∈ h.plan.joint
  · exact Or.inl hj
  have hs : z ∈ h.plan.support := Or.inr hz
  change line r z = 0 at hx
  obtain ⟨j,he,ht,_⟩ := h.strip_at (h.member hs) (h.support_lower hs hj)
    (by rw [hx,abs_zero]; exact (mul_pos two_pos h.radius).le)
  rw [h.joint_eq]
  exact Or.inl (pad_pair (at_axis (he.trans hx) ht))

theorem rect (hp : 0 < orient i (cross j z)) (hx : orient i (cross j z) < 3*ρ)
    (hy : |along j z - (r-ρ)| < ρ) (hd : z ∉ h.plan.joint) :
    z ∈ h.plan.ends i ∪ h.plan.seam := by
  have hh : ρ ≤ dist z (station r ρ j) := by
    rw [h.joint_eq] at hd
    exact le_of_not_gt fun ht => hd (pad_pair (j := j) ht)
  rcases hh.eq_or_lt with he|he
  · exact Or.inr (on_seam he.symm)
  refine Or.inl (h.ends_mem (j := j) ?_)
  have hm : go r ρ j z ∉ closedBall 0 ρ := by
    rwa [mem_closedBall,dist_zero_right,go_norm,not_le]
  rw [arm,mem_preimage]
  cases i
  · refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
    rw [mem_strip,go_re,go_im]
    exact ⟨hy,neg_lt_neg hx,neg_neg_of_pos hp⟩
  refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
  rw [mem_strip,go_re,go_im]
  exact ⟨hy,hp,hx⟩

theorem at_keep (hz : z ∈ h.plan.keep i) :
    ∃ j, orient i (cross j z) = h.plan.coord i z ∧ |along j z - (r-ρ)| < ρ ∧
      (ρ ≤ h.plan.coord i z → |along j z - (r-ρ)| < ρ-2*δ) := by
  have hx : h.plan.coord i z ≤ 3*ρ/2 := hz.2
  have he : h.plan.coord i z = |line r z| :=
    (abs_of_pos hz.1.2.2).symm.trans (abs_orient _ _)
  obtain ⟨j,hj,hy,hu⟩ := h.strip_at (h.member hz.1.1) (h.support_lower hz.1.1 hz.1.2.1)
    (by linarith only [he,hx,h.radius])
  exact ⟨j,by rw [hj]; rfl,hy,by rwa [he]⟩

theorem retained (i : Bool) : h.plan.keep i ⊆ h.plan.ends i ∪ h.plan.seam := by
  intro z hz
  obtain ⟨j,hj,hy,_⟩ := h.at_keep hz
  exact h.rect (hj.symm ▸ hz.1.2.2) (hj.trans_lt ((show h.plan.coord i z ≤ 3*ρ/2 from
    hz.2).trans_lt (by linarith only [h.radius]))) hy hz.1.2.1

theorem buffer (i : Bool) :
    thickening (2*h.plan.δ) (h.plan.cut i) ⊆ h.plan.ends i ∪ h.plan.seam := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  change dist z w < 2*δ at hd
  obtain ⟨j,hj,_,hy⟩ := h.at_keep hw.1
  have h₁ : h.plan.coord i w ≤ 3*ρ/2 := hw.1.2
  have h₂ : 5*ρ/4 ≤ h.plan.coord i w := hw.2
  have h₃ := hy (by linarith only [h₂,h.radius])
  have hc : |orient i (cross j z) - orient i (cross j w)| < 2*δ := by
    rw [orient_dist]
    exact (cross_lip j z w).trans_lt hd
  rw [hj] at hc
  have hm := (along_lip j z w).trans_lt hd
  refine h.rect (i := i) (j := j) ?_ ?_ ?_ ?_
  · linarith only [(abs_lt.mp hc).1,h₂,h.thin,h.positive]
  · linarith only [(abs_lt.mp hc).2,h₁,h.thin,h.positive]
  · rw [abs_lt] at h₃ hm ⊢
    constructor <;> linarith only [hm.1,hm.2,h₃.1,h₃.2]
  intro ht
  have he := (le_abs_self _).trans_lt ((show |h.plan.coord i z| = |line r z| from
    abs_orient i _).trans_lt (h.narrow ht))
  have hu := h.plan.coord_le i w z
  rw [dist_comm] at hu
  linarith only [hu,he,hd,h₂,h.thin,h.positive]

end UniqueCFT.Entropy.Sweep.Splice.Aperture
end
