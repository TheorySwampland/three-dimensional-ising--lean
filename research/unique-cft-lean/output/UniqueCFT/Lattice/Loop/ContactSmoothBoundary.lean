module

public import UniqueCFT.Lattice.Loop.ContactSmoothRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The flared collar has horizontal and oblique line segments as
its boundary. The additional boundary pieces are two disk rims. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Tight Narrow

variable {m L ρ r : ℝ} {o i b : Bool} {z : ℂ}

theorem sign_self (i : Bool) (x : ℝ) : orient i (orient i x) = x := by
  cases i <;> simp [orient]

theorem sign_abs (x : ℝ) : ∃ i, orient i x = |x| := by
  rcases le_total 0 x with hp|hp
  · exact ⟨false,(abs_of_nonneg hp).symm⟩
  exact ⟨true,(abs_of_nonpos hp).symm⟩

private theorem smooth_sign {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (i : Bool) :
    ContDiff ℝ 1 (fun t => orient i (f t)) := by
  cases i
  · exact h
  exact h.neg

def diagonal (m L ρ r : ℝ) (o b i : Bool) :=
  {z | orient b (offset m L ρ o z) = ρ+r/2+orient i (side m z)/4 ∧ ‖z‖ ≤ 20}

theorem diagonal_cover (m L ρ r : ℝ) (o b i : Bool) :
    CurveCover (diagonal m L ρ r o b i) := by
  let y := fun t : ℝ => orient o (L+ρ+orient b (ρ+r/2+orient i t/4))
  let f := fun t : ℝ => (rotation (normalFrame m)).symm ((t:ℂ) + y t*Complex.I)
  have hy : ContDiff ℝ 1 y := smooth_sign (contDiff_const.add
    (smooth_sign (contDiff_const.add ((smooth_sign contDiff_id i).div_const _)) b)) o
  have hf : ContDiff ℝ 1 f :=
    (rotation (normalFrame m)).symm.toContinuousLinearEquiv.contDiff.comp
      (Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const))
  refine (CurveCover.smooth (by norm_num : (-20:ℝ) ≤ 20) hf.contDiffOn).mono ?_
  intro z hz
  let w := rotation (normalFrame m) z
  have hw : |w.re| ≤ 20 :=
    (Complex.abs_re_le_norm w).trans (((rotation _).norm_map z).trans_le hz.2)
  have he : y w.re = w.im := by
    change orient o (L+ρ + orient b (ρ+r/2+orient i (side m z)/4)) =
      (rotation (normalFrame m) z).im
    rw [← hz.1,sign_self,offset,add_comm (L+ρ),sub_add_cancel,height,sign_self,radial_eq]
  refine ⟨w.re,abs_le.mp hw,?_⟩
  unfold f
  rw [he,Complex.re_add_im]
  exact (rotation _).symm_apply_apply z

def diagonals (m L ρ r : ℝ) (o : Bool) := ⋃ b, ⋃ i, diagonal m L ρ r o b i

theorem diagonals_cover (m L ρ r : ℝ) (o : Bool) : CurveCover (diagonals m L ρ r o) := by
  have he : diagonals m L ρ r o =
      (diagonal m L ρ r o false false ∪ diagonal m L ρ r o false true) ∪
      (diagonal m L ρ r o true false ∪ diagonal m L ρ r o true true) := by
    ext z
    simp only [diagonals,mem_iUnion,Bool.exists_bool,mem_union]
  rw [he]
  exact ((diagonal_cover _ _ _ _ _ _ _).union (diagonal_cover _ _ _ _ _ _ _)).union
    ((diagonal_cover _ _ _ _ _ _ _).union (diagonal_cover _ _ _ _ _ _ _))

theorem slope_wall (m L ρ r : ℝ) (o : Bool) :
    Wall {z | |offset m L ρ o z| < ρ+depth r (side m z)} := by
  have hy := ((lines_height m o).shift (L+ρ)).abs
  apply ((hy.level (ρ+r)).union (diagonals_cover m L ρ r o)).mono
  intro z hz
  have he : |offset m L ρ o z| = ρ+depth r (side m z) :=
    frontier_lt_subset_eq hy.cont (continuous_const.add (depth_cont m r)) hz.1
  have hn : ‖z‖ ≤ 20 := by simpa only [mem_closedBall,dist_zero_right] using hz.2
  rcases le_total (|side m z|) (2*r) with hx|hx
  · rw [depth_small hx] at he
    exact Or.inl ⟨he,hn⟩
  right
  obtain ⟨b,hb⟩ := sign_abs (offset m L ρ o z)
  obtain ⟨i,hi⟩ := sign_abs (side m z)
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨i,?_,hn⟩⟩
  rw [depth,max_eq_right (by linarith only [hx] : 0 ≤ (|side m z|-2*r)/4)] at he
  rw [hb,hi,he]
  ring

namespace Size
variable (s : Size L ρ r)
include s

theorem core_cover (m : ℝ) (o : Bool) : CurveCover (frontier (core m L ρ r o)) :=
  (((lines_side m).abs.lt (2*ρ+r)).inter (slope_wall m L ρ r o)).cover
    fun _ hz => s.in_bound (s.room_box (Or.inl hz))

theorem room_cover (m : ℝ) (o : Bool) : CurveCover (frontier (room m L ρ r o)) :=
  cover_union (s.core_cover m o)
    (cover_union (s.base_record m o false).1 (s.base_record m o true).1)

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
