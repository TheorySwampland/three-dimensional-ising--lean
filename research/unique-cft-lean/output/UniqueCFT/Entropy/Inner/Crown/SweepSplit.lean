module

public import UniqueCFT.Entropy.Inner.Crown.SweepGuard
public import UniqueCFT.Entropy.Inner.Crown.SweepPatch
import UniqueCFT.Geometry.Polygon.Cycle
import Mathlib.Tactic.Linarith

/-! The same two-wing split works at every radius of the track. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r l : ℝ} {g : Layout} {z : ℂ}

private theorem norm_rounded (hz : z ∈ rounded n l r) : ‖z‖ ≤ r + n*l := by
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_rounded.mp hz
  have ht : ‖centerMap n x‖ ≤ n*l := by
    rw [centerMap_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, l := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul,edge_exp,Circle.norm_coe,mul_one,Real.norm_eq_abs,
          abs_of_nonpos (show x j ≤ 0 from hx.2 j)]
        exact neg_le.mp (hx.1 j)
      _ = _ := by simp
  exact (norm_le_norm_sub_add z (centerMap n x)).trans
    (add_le_add (by simpa only [dist_eq_norm] using hd.le) ht)

theorem Track.body_envelope (h : g.Track n N b e) (hr : r ∈ Icc b e) :
    g.body n r ⊆ g.envelope := by
  intro z hz
  refine ⟨?_,h.guard_below hr hz⟩
  have hp := h.pos hr
  have hu := hr.2.trans h.stop
  have hl : g.span r ≤ 4*N := by
    rw [span]
    linarith only [h.size,mul_nonneg hp.le g.sine]
  have ha : ‖g.anchor r‖ ≤ 4*N := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [anchor,abs_of_nonneg (sub_nonneg.mpr (h.space hr)),abs_neg,
      abs_of_nonneg (mul_nonneg hp.le g.c_pos.le)]
    linarith only [h.size,mul_nonneg hp.le g.sine,
      mul_le_mul_of_nonneg_left g.upper hp.le,hu]
  have hx : z - g.anchor r ∈ rounded n (g.span r) r := hz
  refine (norm_le_norm_sub_add z (g.anchor r)).trans ((add_le_add (norm_rounded hx) ha).trans ?_)
  rw [h.radius]
  linarith only [hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (cast_large h.large) h.positive.le,h.positive]

theorem Track.split (h : g.Track n N b e) :
    g.Split (g.upperPart b) (g.stadium b) (g.outerPart b) := by
  have hb : b ∈ Icc b e := ⟨le_rfl,h.ordered⟩
  have hn : 0 < n := by have := h.large; omega
  have hc := (stadium_body hn (h.space hb)).trans (h.body_envelope hb)
  exact ⟨union_subset (union_subset (fun _ hz => hz.1.1) hc) (fun _ hz => hz.1.1),
    h.patch_stadium hb,h.joint_stadium hb,fun _ hz => hz.2,
    fun _ hz => by simpa only [Set.mem_ofPred_eq,neg_mul] using hz.2,
    Set.disjoint_left.mpr fun _ hz => hz.1.2,
    Set.disjoint_left.mpr fun _ hz => hz.1.2⟩

end UniqueCFT.Geometry.Crown.Layout
end
