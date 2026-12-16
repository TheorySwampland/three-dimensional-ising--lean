module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Strip
import Mathlib.Tactic.Linarith

/-! The retained parts and all the allowed guard levels in either
station belong to their assigned contact, up to the outer circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z : ℂ} {i : Bool}

theorem on_axis (hz : z ∈ p.plan.B \ p.plan.hole) (hx : p.plan.x z = 0) :
    z ∈ p.plan.joint ∪ p.plan.seam := by
  by_cases hj : z ∈ p.plan.joint
  · exact Or.inl hj
  have hs : z ∈ p.plan.support := Or.inr hz
  change p.axisCut z = 0 at hx
  apply Or.inl
  rw [p.joint_eq]
  rcases p.strip hs hj (by rw [hx,abs_zero]; linarith only [p.size]) with hh|hh
  · exact Or.inl ⟨hz.1,by rw [← hh.1,hx,abs_zero]; exact half_pos p.size,
      by linarith only [hh.2,p.size],p.above_hole hs hj⟩
  apply Or.inr
  rw [pad,mem_preimage,mem_ball,dist_zero_right]
  have he : (p.localFrame z).re = 0 := by rw [p.frame_real,← hh.1,hx,neg_zero]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
    rw [he,abs_zero,zero_add,p.frame_imag]; exact hh.2.1)

theorem rect (ht : 0 < orient i (p.across z)) (hx : orient i (p.across z) < 3*p.ρ)
    (hy : |p.high z-(p.r-p.ρ)| < p.ρ) (hd : z ∉ p.plan.joint) :
    z ∈ p.finger i ∪ p.plan.seam := by
  rw [p.joint_eq] at hd
  have hm : p.ρ ≤ ‖p.localFrame z‖ := le_of_not_gt fun hh =>
    hd (Or.inr (by rwa [pad,mem_preimage,mem_ball,dist_zero_right]))
  rcases hm.eq_or_lt with he|he
  · exact Or.inr (show z ∈ p.ring by rwa [ring,mem_preimage,mem_sphere,dist_zero_right,eq_comm])
  apply Or.inl
  have hu : p.localFrame z ∉ closedBall 0 p.ρ := by
    rwa [mem_closedBall,dist_zero_right,not_le]
  rw [finger,mem_preimage]
  cases i
  · refine ⟨strip_subset_tube _ _ _ ?_,hu⟩
    rw [mem_strip,p.frame_real,p.frame_imag]
    exact ⟨hy,neg_lt_neg hx,neg_neg_of_pos ht⟩
  refine ⟨strip_subset_tube _ _ _ ?_,hu⟩
  rw [mem_strip,p.frame_real,p.frame_imag]
  exact ⟨hy,ht,hx⟩

theorem inside_flank (hz : z ∈ p.plan.wing i) (hh : p.inward z)
    (hu : p.plan.coord i z ≤ 7*p.ρ/4) : z ∈ p.flank i := by
  have he : orient i z.re = p.plan.coord i z := by rw [← hh.1]; rfl
  refine ⟨by linarith only [hh.2,p.size],he.symm ▸ hz.2.2,
    he.trans_lt (by linarith only [hu,p.size]),?_⟩
  apply or_iff_not_imp_left.mpr
  intro hn
  have ht : |z.re| < p.ρ/2 := by
    rw [← abs_orient i z.re,he,abs_of_pos hz.2.2,← he]
    exact lt_of_not_ge hn
  have hd := p.above_hole hz.1 hz.2.1
  rcases hz.1 with hv|hb
  · cases i
    · exact hv.resolve_right fun h₀ => (p.outlet h₀).not_ge hz.2.2.le
    exact hv.resolve_left fun h₀ => (p.inlet h₀).not_ge (neg_pos.mp hz.2.2).le
  exact (hz.2.1 (by rw [p.joint_eq]; exact .inl ⟨hb.1,ht,by linarith only [hh.2,p.size],hd⟩)).elim

theorem retained (hz : z ∈ p.plan.wing i) (hu : p.plan.coord i z ≤ 7*p.ρ/4) :
    z ∈ p.plan.ends i ∪ p.plan.seam := by
  have he : |p.axisCut z| = p.plan.coord i z :=
    (abs_orient i _).symm.trans (abs_of_pos hz.2.2)
  rcases p.strip hz.1 hz.2.1 (he.trans_le (by linarith only [hu,p.size])) with hh|hh
  · rw [p.ends_eq]
    exact Or.inl (Or.inl (p.inside_flank hz hh hu))
  have hk : orient i (p.across z) = p.plan.coord i z := by rw [← hh.1]; rfl
  rw [p.ends_eq]
  exact (p.rect (hk.symm ▸ hz.2.2) (hk.trans_lt (by linarith only [hu,p.size])) hh.2.1 hz.2.1).imp_left Or.inr

theorem buffer_flank {w : ℂ} (_hw : w ∈ p.plan.wing i)
    (hl : 5*p.ρ/4 ≤ p.plan.coord i w) (hu : p.plan.coord i w ≤ 7*p.ρ/4)
    (hd : dist z w < 2*p.δ) (hh : p.inward w) : z ∈ p.flank i := by
  have ht : |orient i z.re - p.plan.coord i w| < 2*p.δ := by
    change |orient i z.re - orient i (p.axisCut w)| < _
    rw [hh.1,orient_dist]
    exact (cross_lip false z w).trans_lt hd
  have hk : |z.im-w.im| < 2*p.δ := (cross_lip true z w).trans_lt hd
  refine ⟨?_,?_,?_,Or.inl ?_⟩
  · rw [abs_lt] at hk ⊢
    obtain ⟨ha,hb⟩ := abs_lt.mp hh.2
    constructor <;> linarith only [ha,hb,hk.1,hk.2,p.thin,p.gap]
  · linarith only [(abs_lt.mp ht).1,hl,p.thin,p.gap]
  · linarith only [(abs_lt.mp ht).2,hu,p.thin,p.gap]
  linarith only [(abs_lt.mp ht).1,hl,p.thin,p.gap]

theorem buffer_finger {w : ℂ} (hw : w ∈ p.plan.wing i)
    (hl : 5*p.ρ/4 ≤ p.plan.coord i w) (hu : p.plan.coord i w ≤ 7*p.ρ/4)
    (hd : dist z w < 2*p.δ) (hh : p.outside w) : z ∈ p.finger i ∪ p.plan.seam := by
  have he : |p.axisCut w| = p.plan.coord i w :=
    (abs_orient i _).symm.trans (abs_of_pos hw.2.2)
  have ht : |orient i (p.across z) - p.plan.coord i w| < 2*p.δ := by
    change |orient i (p.across z) - orient i (p.axisCut w)| < _
    rw [hh.1,orient_dist]
    exact (p.across_lip z w).trans_lt hd
  have hk := hh.2.2 (by rw [← hh.1,he]; linarith only [hl,p.size])
  have hm := (p.high_lip z w).trans_lt hd
  refine p.rect (i := i) ?_ ?_ ?_ ?_
  · linarith only [(abs_lt.mp ht).1,hl,p.thin,p.gap]
  · linarith only [(abs_lt.mp ht).2,hu,p.thin,p.gap]
  · rw [abs_lt] at hk hm ⊢
    constructor <;> linarith only [hm.1,hm.2,hk.1,hk.2]
  intro hj
  have hq := (le_abs_self _).trans_lt ((show |p.plan.coord i z| = |p.axisCut z| from
    abs_orient i _).trans_lt (p.narrow_joint hj))
  have hv := p.plan.coord_le i w z
  rw [dist_comm] at hv
  linarith only [hv,hq,hd,hl,p.thin,p.gap]

theorem buffer {w : ℂ} (hw : w ∈ p.plan.wing i)
    (hl : 5*p.ρ/4 ≤ p.plan.coord i w) (hu : p.plan.coord i w ≤ 7*p.ρ/4)
    (hd : dist z w < 2*p.δ) : z ∈ p.plan.ends i ∪ p.plan.seam := by
  have he : |p.axisCut w| = p.plan.coord i w :=
    (abs_orient i _).symm.trans (abs_of_pos hw.2.2)
  rcases p.strip hw.1 hw.2.1 (he.trans_le (by linarith only [hu,p.size])) with hh|hh
  · rw [p.ends_eq]
    exact .inl (.inl (p.buffer_flank hw hl hu hd hh))
  rw [p.ends_eq]
  exact (p.buffer_finger hw hl hu hd hh).imp_left Or.inr

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
