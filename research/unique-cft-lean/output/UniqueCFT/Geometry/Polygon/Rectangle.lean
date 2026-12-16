module

public import UniqueCFT.Geometry.Polygon.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact rectangular core and bounding rectangles for a body with
two generating directions, including its unequal intermediate stage. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

variable {L : Fin 2 → ℝ} {r q : ℝ} {z : ℂ}

theorem center_two (x : Fin 2 → ℝ) : centerMap 2 x = ⟨x 0,x 1⟩ := by
  apply Complex.ext <;> simp [centerMap_apply,Fin.sum_univ_two,edgeVector_re,edgeVector_im,turn]

theorem mem_frame_two : z ∈ frame L ↔ z.re ∈ Icc (-(L 0)) 0 ∧ z.im ∈ Icc (-(L 1)) 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [center_two]
    exact ⟨⟨hx.1 0,hx.2 0⟩,hx.1 1,hx.2 1⟩
  · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
    refine ⟨![z.re,z.im], ⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · intro i
      fin_cases i
      · exact hx'
      · exact hy'
    · rw [center_two]
      rfl

theorem body_two_outer (hy : L 1 = 2*(q-r)) (hz : z ∈ body L r) :
    r-q-q < z.im ∧ z.im < r-q+q ∧ -(L 0)-r < z.re ∧ z.re < 0+r := by
  obtain ⟨c,hc,hd⟩ := mem_body.mp hz
  obtain ⟨⟨hx,hx'⟩,ha,ha'⟩ := mem_frame_two.mp hc
  rw [dist_eq_norm] at hd
  have hre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hd)
  have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hd)
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  exact ⟨by linarith only [him.1,ha,hy],by linarith only [him.2,ha'],
    by linarith only [hre.1,hx],by linarith only [hre.2,hx']⟩

theorem body_two_inner (hr : 0 < r) (hq : r ≤ q) (hy : L 1 = 2*(q-r))
    (hz : r-q-q < z.im ∧ z.im < r-q+q ∧ -(L 0) < z.re ∧ z.re < 0) :
    z ∈ body L r := by
  obtain ⟨y,hy',hdy⟩ : ∃ y ∈ Icc (-(L 1)) 0, |z.im-y| < r := by
    have hle : -(L 1) ≤ 0 := by linarith only [hq,hy]
    rcases le_total z.im (-(L 1)) with he | he
    · refine ⟨_,⟨le_rfl,hle⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith only [he,hr,hz.1,hy]
    rcases le_total z.im 0 with hf | hf
    · exact ⟨_,⟨he,hf⟩,by simpa using hr⟩
    · exact ⟨0,⟨hle,le_rfl⟩,abs_lt.mpr ⟨by linarith only [hf,hr],
        by linarith only [hz.2.1]⟩⟩
  refine mem_body.mpr ⟨⟨z.re,y⟩,mem_frame_two.mpr ⟨⟨hz.2.2.1.le,hz.2.2.2.le⟩,hy'⟩,?_⟩
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simpa using hdy)


end UniqueCFT.Geometry.Polygon
end
