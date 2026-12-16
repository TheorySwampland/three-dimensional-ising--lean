module

public import UniqueCFT.Lattice.Curve.SeparatorSlot
import Mathlib.Tactic.Linarith

/-! The two wings cover the remaining condition outside the
interior disks. The parts retained near the crossing lie in the
terminal arms after deletion of the boundary circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

theorem off_edge (hr : 0 < r) (hz : z ∉ S.edge r) (hn : z ∉ S.allStones r) (i : Fin S.count) :
    r < ‖S.q i z + (r:ℂ)*Complex.I‖ := by
  have h : r ≤ ‖S.q i z + (r:ℂ)*Complex.I‖ :=
    le_of_not_gt fun he => hn (mem_iUnion.mpr ⟨i,he⟩)
  refine lt_of_le_of_ne h fun he => hz (.inr (mem_iUnion.mpr ⟨i,?_⟩))
  rw [S.stone_frame,frame_disk,frontier_ball _ hr.ne',mem_sphere,
    ← (rotation (S.θ i)).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply,
    dist_eq_norm,← frame,S.frame_eq,← he]

namespace Channel

variable (g : S.Channel r)

theorem active (hz : z ∈ g.support) (hn : dist z (S.p i) ≤ 4*r) :
    z ∈ B ∧ -2*r + (S.q i z).re^2/(20*r) < (S.q i z).im ∧ (S.q i z).im < 0 := by
  have ht := hn.trans (show 4*r ≤ 5*r by linarith only [g.pos])
  have hu : z ∉ U ∪ V := fun h => g.clear i z ht
    (subset_closure (h.imp Or.inr id))
  have he := hz.resolve_left hu
  exact ⟨he.1,g.bottom i z hn he.2,(g.guard i).below ((S.norm_q i z).trans_le ht)
    ((S.mem_local i z).mpr he.1)⟩

include g in
theorem sign_iff (b : Bool) (hn : dist z (S.p i) ≤ 5*r) :
    0 < orient b (S.s z) ↔ 0 < orient b (S.x i z) := by
  cases b
  · exact (g.sign i z hn).1
  simpa only [orient,ite_true,neg_pos] using (g.sign i z hn).2

theorem strip (hz : z ∈ g.support) (hn : dist z (S.p i) ≤ 4*r) :
    -2*r < (S.q i z).im ∧ (S.q i z).im < 0 := by
  have hh := g.active hz hn
  refine ⟨(le_add_of_nonneg_right ?_).trans_lt hh.2.1,hh.2.2⟩
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) g.pos.le)

theorem on_axis (hz : z ∈ closure g.support) (hs : S.s z = 0) :
    ∃ i, dist z (S.p i) < r := by
  rw [support,closure_union,closure_union] at hz
  rcases hz with (hu | hv) | hb
  · exact False.elim ((S.positive _ hu).ne' hs)
  · exact False.elim ((S.negative _ hv).ne hs)
  exact g.near _ (closure_mono sdiff_subset hb) hs
    (closure_minimal (sdiff_subset_compl B g.H) g.opened.isClosed_compl hb)

theorem axis_stone (hz : z ∈ g.support) (hs : S.s z = 0) : z ∈ S.allStones r := by
  obtain ⟨i,hi⟩ := g.on_axis (subset_closure hz) hs
  obtain ⟨ha,hb⟩ := g.sign i z (by linarith only [hi,g.pos])
  have hx : S.x i z = 0 := le_antisymm
    (le_of_not_gt fun hh => hs.not_gt (ha.mpr hh)) (le_of_not_gt fun hh => hs.not_lt (hb.mpr hh))
  have he : (S.q i z).re = 0 := abs_eq_zero.mp ((S.abs_x i z).symm.trans (by rw [hx,abs_zero]))
  have hq : S.q i z + (r:ℂ)*Complex.I = (((S.q i z).im+r : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [he]
  obtain ⟨hl,hr⟩ := g.strip hz (i := i) (by linarith only [hi,g.pos])
  refine mem_iUnion.mpr ⟨i,?_⟩
  change ‖S.q i z + (r:ℂ)*Complex.I‖ < r
  rw [hq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith only [hl,hr]

theorem retained (b : Bool) : g.keep b ⊆ S.allPads r b ∪ S.edge r := by
  rintro z ⟨hw,hk⟩
  by_cases he : z ∈ S.edge r
  · exact .inr he
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hk
  obtain ⟨hl,hr⟩ := g.strip hw.1 hi.le
  exact .inl (mem_iUnion.mpr ⟨i,(g.sign_iff b (i := i)
    (by linarith only [hi,g.pos])).mp hw.2.2,by linarith only [hx,g.pos],hl,hr,
    off_edge g.pos he hw.2.1 i⟩)

theorem remainder : B \ g.hole ⊆ g.wing false ∪ g.wing true ∪ S.allStones r := by
  intro z hz
  by_cases he : z ∈ S.allStones r
  · exact .inr he
  have hh : z ∈ g.support := .inr ⟨hz.1,fun h => hz.2 ⟨⟨hz.1,h⟩,he⟩⟩
  rcases lt_or_gt_of_ne (show S.s z ≠ 0 from fun hs => he (g.axis_stone hh hs)) with hs | hs
  · exact .inl (.inr ⟨hh,he,neg_pos.mpr hs⟩)
  exact .inl (.inl ⟨hh,he,hs⟩)

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
