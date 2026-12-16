module

public import UniqueCFT.Lattice.Loop.ContactBoard
import Mathlib.Tactic.Linarith

/-!
The material removed between the two bridges is strictly inside the
conditioning region. The estimate uses the same physical margin on a
one-sided cut and on the line crossing both components of the overlap.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve

theorem height_le_norm (m : ℝ) (o : Bool) (z : ℂ) : |height m o z| ≤ ‖z‖ := by
  rw [height,abs_orient,← radial_eq]
  exact (Complex.abs_im_le_norm _).trans_eq ((rotation (normalFrame m)).norm_map z)

theorem norm_le_axes (m : ℝ) (o : Bool) (z : ℂ) :
    ‖z‖ ≤ |side m z| + |height m o z| := by
  rw [height,abs_orient,← radial_eq,← (rotation (normalFrame m)).norm_map z]
  exact Complex.norm_le_abs_re_add_abs_im _

namespace Board

variable (p : Board) {o : Bool} {z w : ℂ}

theorem ray_mem (ho : p.active o) (hx : |side p.m z| < 2*p.ρ)
    (hy : 0 < height p.m o z) (hn : ‖z‖ ∈ Ioo p.L p.D) : z ∈ p.E := by
  apply (p.track.on_strip p.range (by linarith only [hx,p.pos,p.small] :
    |side p.m z| < lineWidth)).mpr
  refine ⟨hn,ho.imp_right ?_⟩
  rintro rfl
  exact hy

theorem outer_mem (ho : p.active o) (hz : z ∈ outerBase p.m p.D p.ρ o) : z ∈ p.E := by
  obtain ⟨hx,hy⟩ := outerBase_bound hz
  have hl := (abs_lt.mp hy).1
  have hu := (abs_lt.mp hy).2
  have ht : p.L < height p.m o z := by linarith only [hl,p.step,p.tiny]
  refine p.ray_mem ho (by linarith only [hx,p.pos]) (by linarith only [ht,p.lower])
    ⟨ht.trans_le ((le_abs_self _).trans (height_le_norm _ _ _)),?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith only [p.lower,p.step] : 0 ≤ p.D)).mp
  rw [← height_sq p.m o]
  have hh : height p.m o z < p.D := by linarith only [hu]
  linarith only [(mem_outerBase p.pos).mp hz,
    mul_lt_mul_of_pos_right hh (show 0 < p.D-p.ρ by linarith only [p.small_outer,p.pos])]

theorem inner_mem (ho : p.active o) (hz : z ∈ innerBase p.m p.L p.ρ o) : z ∈ p.E := by
  have hy := abs_lt.mp hz.2.1
  have hp : 0 < height p.m o z := by linarith only [hy.1,p.small_inner,p.pos]
  refine p.ray_mem ho (by linarith only [hz.1,p.pos]) hp ⟨?_,?_⟩
  · apply (sq_lt_sq₀ (by linarith only [p.lower] : 0 ≤ p.L) (norm_nonneg _)).mp
    rw [← height_sq p.m o]
    exact hz.2.2.1
  have ht := norm_le_axes p.m o z
  rw [abs_of_pos hp] at ht
  linarith only [ht,hz.1,hy.2,p.step,p.tiny]

theorem joint_subset : p.rail.joint ⊆ p.E \ p.hole := by
  intro z hz
  obtain ⟨o,ho,hz⟩ := p.joint_cases hz
  rcases hz with hz|hz
  · exact ⟨p.outer_mem ho hz,fun hh => hh.2.2 ⟨o,ho,Or.inr (Or.inl hz)⟩⟩
  exact ⟨p.inner_mem ho hz,fun hh =>
    hh.2.2 ⟨o,ho,Or.inr (Or.inr ⟨hz.2.1,hz.2.2.2⟩)⟩⟩

theorem joint_width (hz : z ∈ p.rail.joint) : |side p.m z| ≤ p.ρ := by
  obtain ⟨o,_,hz⟩ := p.joint_cases hz
  rcases hz with hz|hz
  · exact (outerBase_bound hz).1.le
  linarith only [hz.1,p.pos]

theorem ray_choice (hz : z ∈ p.E) (hx : |side p.m z| < 2*p.ρ) :
    ∃ o, p.active o ∧ 0 ≤ height p.m o z := by
  rcases le_total 0 (projection z p.m) with he|he
  · exact ⟨false,Or.inr rfl,he⟩
  have hi := ((p.track.on_strip p.range (by linarith only [hx,p.pos,p.small] :
    |side p.m z| < lineWidth)).mp hz).2
  exact ⟨true,Or.inl (hi.resolve_right he.not_gt),neg_nonneg.mpr he⟩

theorem hole_margin (hz : z ∈ p.hole) :
    p.L+p.δ ≤ ‖z‖ ∧ ‖z‖ ≤ p.D-p.δ := by
  obtain ⟨he,hx,hd⟩ := hz
  obtain ⟨o,ho,hy⟩ := p.ray_choice he hx
  have hl : p.L < ‖z‖ := (p.track.band z he).1
  have hm := norm_le_axes p.m o z
  have hn := height_le_norm p.m o z
  rw [abs_of_nonneg hy] at hm hn
  constructor
  · by_contra! h
    apply hd
    refine ⟨o,ho,Or.inr (Or.inr ⟨abs_lt.mpr ⟨?_,?_⟩,?_⟩)⟩
    · linarith only [hl,hm,hx,p.pos]
    · linarith only [hn,h,p.thin,p.pos]
    have ht : height p.m o z - (p.L+12*p.ρ) < -(10*p.ρ) := by
      linarith only [hn,h,p.thin,p.pos]
    have hv := (sq_lt_sq₀ (by linarith only [p.pos] : 0 ≤ 10*p.ρ)
      (by linarith only [ht,p.pos] : 0 ≤ -(height p.m o z - (p.L+12*p.ρ)))).mpr
      (by linarith only [ht])
    linarith only [hv,sq_nonneg (side p.m z)]
  by_contra! h
  apply hd
  refine ⟨o,ho,Or.inl ?_⟩
  have hs : 8*p.ρ ≤ p.D-p.δ := by linarith only [p.lower,p.step,p.thin,p.tiny]
  have huv := near_arc p.pos hs hy hx.le (by
    rw [height_sq]
    exact pow_le_pow_left₀ (by linarith only [hs,p.pos]) h.le 2)
  linarith only [huv,p.thin,p.pos]

theorem hole_inside (hz : z ∈ p.hole) (hw : dist z w < p.δ) : w ∈ p.E := by
  obtain ⟨hl,hu⟩ := p.hole_margin hz
  have hx := hz.2.1
  have he := (side_dist p.m z w).trans_lt hw
  have hsw : |side p.m w| < lineWidth := by
    rw [abs_lt]
    constructor <;> linarith only [(abs_lt.mp he).1,(abs_lt.mp he).2,(abs_lt.mp hx).1,
      (abs_lt.mp hx).2,p.thin,p.pos,p.small]
  apply (p.track.on_strip p.range hsw).mpr
  have hd := abs_lt.mp ((abs_norm_sub_norm_le z w).trans_lt ((dist_eq_norm z w).symm.trans_lt hw))
  refine ⟨⟨?_,?_⟩,?_⟩
  · change p.L < ‖w‖
    linarith only [hd.2,hl]
  · change ‖w‖ < p.D
    linarith only [hd.1,hu]
  have hr := ((p.track.on_strip p.range (by linarith only [hx,p.pos,p.small] :
    |side p.m z| < lineWidth)).mp hz.1).2
  apply hr.imp_right
  intro hp
  have ht : ‖z‖ ≤ |side p.m z| + |projection z p.m| := norm_le_axes p.m false z
  rw [abs_of_pos hp] at ht
  have hv : |projection z p.m - projection w p.m| < p.δ :=
    (height_dist p.m false z w).trans_lt hw
  linarith only [ht,(abs_lt.mp hv).2,hl,hx,p.small_inner,p.pos]

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
