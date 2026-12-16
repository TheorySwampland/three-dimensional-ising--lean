module

public import UniqueCFT.Lattice.Planar.Mixed.ConeMovement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A marked point stays in its original local configuration until
its first move. Any cone and the two cropped regions there are
therefore available without a differentiability assumption at the mark. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition.Cutoff

open Set Narrow Metric Filter
open scoped Topology

variable {U W V A A' : Set ℂ} {q e : ℂ} {r κ l t : ℝ} {c : Cutoff}

theorem added_inside (h : PlanePartition U W V) (c : Cutoff) (hr : 0 < r) (t : ℝ) :
    rest U V (c.width t) ∩ grow U V ((c.add q hr).width t) ⊆
      rest U V (c.width t) ∩ ball q r := by
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  by_contra hn
  have hc := c.add_outside hr (le_of_not_gt fun hh => hn (mem_ball.mpr hh))
  have hi := hz'.resolve_left (fun hu => disjoint_left.mp h.left_right hu hz.1)
  have hl := hi.2
  rw [width,hc] at hl
  exact hz.2.not_gt hl

theorem grow_agrees (hz : ∀ z ∈ ball q l, c.val z = 0) {A : Set ℂ}
    (ha : A ⊆ ball q l) (U V : Set ℂ) (t : ℝ) :
    grow U V (c.width t) ∩ A = U ∩ A := by
  apply Subset.antisymm _ (inter_subset_inter subset_union_left Subset.rfl)
  rintro z ⟨(hu|⟨_,he⟩),hA⟩
  · exact ⟨hu,hA⟩
  rw [width,hz z (ha hA),mul_zero] at he
  exact False.elim (infDist_nonneg.not_gt he)

theorem rest_agrees (h : PlanePartition U W V) (hn : U.Nonempty)
    (hz : ∀ z ∈ ball q l, c.val z = 0) {A : Set ℂ} (ha : A ⊆ ball q l) (t : ℝ) :
    rest U V (c.width t) ∩ A = V ∩ A := by
  refine Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) ?_
  rintro z ⟨hv,hA⟩
  refine ⟨⟨hv,?_⟩,hA⟩
  rw [width,hz z (ha hA),mul_zero]
  exact h.infDist_pos hn hv

theorem cone_agrees (ha : InwardCone A q r κ e)
    (hl : l ∈ Ioc 0 r) (hi : A' ∩ ball q l = A ∩ ball q l) :
    InwardCone A' q (l/8) ((min κ 1)/4) e := by
  have hk := ha.width
  refine InwardCone.of_dense (by linarith only [hl.1]) (by positivity) ha.unit ?_
  rintro p ⟨hp,hp'⟩ a h w hw
  have hv : p ∈ ball q l := ball_subset_ball (by linarith only [hl.1]) hp'
  have hm : p ∈ A := (hi.subset (show p ∈ A' ∩ ball q l from ⟨hp,hv⟩)).1
  have hn : w ∈ closure A := ha.slide p
    ⟨subset_closure hm,ball_subset_ball (by linarith only [hl.1,hl.2]) hv⟩ a
    ⟨h.1,by linarith only [h.2,hl.1,hl.2]⟩
    (ball_subset_ball (mul_le_mul_of_nonneg_right
      (by linarith only [hk,min_le_left κ (1:ℝ)] : min κ 1 / 4 ≤ κ) h.1.le) hw)
  have hx := InwardCone.step_region ha.unit hp' h hw
  refine _root_.mem_closure_iff.mpr ?_
  intro O ho hz
  obtain ⟨x,hx',he⟩ := _root_.mem_closure_iff.mp hn
    (O ∩ ball q l) (ho.inter isOpen_ball) ⟨hz,hx⟩
  exact ⟨x,hx'.1,(hi.symm.subset ⟨he,hx'.2⟩).1⟩

theorem fresh_cones (h : PlanePartition U W V) (hn : U.Nonempty)
    (hu : InwardCone U q r κ e) (hv : InwardCone V q r κ (-e))
    (hl : l ∈ Ioc 0 r) (hz : ∀ z ∈ ball q l, c.val z = 0) (t : ℝ) :
    InwardCone (grow U V (c.width t)) q (l/8) ((min κ 1)/4) e ∧
    InwardCone (rest U V (c.width t)) q (l/8) ((min κ 1)/4) (-e) :=
  ⟨cone_agrees hu hl (grow_agrees hz Subset.rfl U V t),
    cone_agrees hv hl (rest_agrees h hn hz Subset.rfl t)⟩

end UniqueCFT.Entropy.Planar.PlanePartition.Cutoff
end
