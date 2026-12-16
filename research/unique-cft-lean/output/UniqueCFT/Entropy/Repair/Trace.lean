module

public import UniqueCFT.Entropy.Repair.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each traced signed arc yields local tests from both endpoints.
The normalization is the same as for the physical pressure reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Geometry.FourArc Real Set Metric Sweep.Anchor

variable {G : CapGraph} {s N θ δ β r φ : ℝ} {p u v : Plane} {z : ℂ}

theorem frame_tip (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (N : ℝ) (p : Plane) (θ φ : ℝ) :
    frame N p θ s δ (tip (N*|s|) φ) = asComplex
      (circleArc (N • p) (normal θ) (N*s) (θ + δ*sign s*φ)) := by
  apply Complex.ext
  · rw [frame,Complex.add_re,turn_re]
    rcases hs.lt_or_gt with hs|hs <;> rcases hd with rfl|rfl <;>
      simp [tip,face,asComplex,circleArc,arcEnd,normal,sin_add,
        sign_of_neg,sign_of_pos,hs,abs_of_neg,abs_of_pos] <;> ring
  rw [frame,Complex.add_im,turn_im]
  rcases hs.lt_or_gt with hs|hs <;> rcases hd with rfl|rfl <;>
    simp [tip,face,asComplex,circleArc,arcEnd,normal,cos_add,
      sign_of_neg,sign_of_pos,hs,abs_of_neg,abs_of_pos] <;> ring

private theorem arc_mem (p u v : Plane) (s : ℝ)
    (hθ : θ ∈ uIcc (angle u) (angle v)) : circleArc p u s θ ∈ arcSection p u v s := by
  have hc : Continuous (arcAngle u v) := by unfold arcAngle; fun_prop
  have ht : θ ∈ uIcc (arcAngle u v 0) (arcAngle u v 1) := by simpa [arcAngle] using hθ
  obtain ⟨x,hx,he⟩ := intermediate_value_uIcc hc.continuousOn ht
  rw [uIcc_of_le zero_le_one] at hx
  exact ⟨x,hx,by rw [arcPath,he]⟩

private theorem point_top (G : CapGraph) (p : Plane) (hx : p.1 ∈ Icc 0 G.b)
    (hy : G.height p.1 = p.2) : |p.1| ≤ G.T/4 ∧ G.T/2 ≤ p.2 := by
  have hh : |p.1| ≤ G.T/4 := (abs_of_nonneg hx.1).trans_le (hx.2.trans G.short)
  exact ⟨hh,(G.height_range (by linarith only [hh,G.pos] : |p.1| ≤ G.T/2)).1.trans_eq hy⟩

private theorem left_angles (hn : 0 < N) (ht : ArcTrace G (N • p) u v (N*s))
    (hb : β ≤ |angle v - angle u|) (hφ : φ ∈ Icc 0 β) :
    angle u + 1 * sign s * φ ∈ uIcc (angle u) (angle v) ∧
    angle v + -1 * sign s * φ ∈ uIcc (angle u) (angle v) := by
  have hd : 0 < s * (angle v-angle u) :=
    pos_of_mul_pos_right (by rw [← mul_assoc]; exact ht.direction) hn.le
  rcases mul_pos_iff.mp hd with ⟨hs,ha⟩|⟨hs,ha⟩
  · rw [abs_of_pos ha] at hb
    rw [sign_of_pos hs,uIcc_of_le (sub_pos.mp ha).le]
    constructor <;> constructor <;> linarith only [hb,hφ.1,hφ.2]
  rw [abs_of_neg ha] at hb
  rw [sign_of_neg hs,uIcc_of_ge (sub_neg.mp ha).le]
  constructor <;> constructor <;> linarith only [hb,hφ.1,hφ.2]

theorem branch_head (hn : 0 < N) (ht : ArcTrace G (N • p) u v (N*s))
    (hx : (N • p).1 ∈ Icc 0 G.b) (ha : |angle u| ≤ 1/4) (hb : β ≤ |angle v-angle u|) :
    Branch G N p (angle u) s 1 β := by
  have hs := right_ne_zero_of_mul (left_ne_zero_of_mul ht.direction.ne')
  have hp := point_top G _ hx (ht.trace _ ht.graph.start)
  refine ⟨hn,hs,Or.inr rfl,ha,hp.1,hp.2,fun φ hφ => ?_⟩
  rw [frame_tip hs (Or.inr rfl),ht.start]
  exact ht.trace _ (arc_mem _ _ _ _ (left_angles hn ht hb hφ).1)

theorem branch_tail (hn : 0 < N) (ht : ArcTrace G (N • p) u v (N*s))
    (hx : (N • arcEnd p u v s).1 ∈ Icc 0 G.b) (ha : |angle v| ≤ 1/4)
    (hb : β ≤ |angle v-angle u|) :
    Branch G N (arcEnd p u v s) (angle v) s (-1) β := by
  have hs := right_ne_zero_of_mul (left_ne_zero_of_mul ht.direction.ne')
  have hx' := ht.trace _ ht.graph.finish
  rw [scale_end] at hx'
  have hp := point_top G _ hx hx'
  refine ⟨hn,hs,Or.inl rfl,ha,hp.1,hp.2,fun φ hφ => ?_⟩
  have he (θ : ℝ) : circleArc (N • arcEnd p u v s) v (N*s) θ =
      circleArc (N • p) u (N*s) θ := by
    rw [← scale_end,circleArc,circleArc,arcEnd,arcEnd,arcEnd]
    simp only [smul_sub]
    abel
  rw [frame_tip hs (Or.inl rfl),ht.finish,he]
  exact ht.trace _ (arc_mem _ _ _ _ (left_angles hn ht hb hφ).2)

theorem branch_support {A : Set ℂ} (hn : 0 < N) (hs : s ≠ 0)
    (hd : δ = -1 ∨ δ = 1) (hu : normal (angle u) = u)
    (ht : Supports A (N • p) u (N*s)) :
    ball (pole (N*|s|)) (N*|s|) ⊆ localSide A N p (angle u) s δ := by
  have he : frame N p (angle u) s δ (pole (N*|s|)) = asComplex (N • p - (N*s) • u) := by
    conv_rhs => rw [← hu]
    apply Complex.ext
    · rw [frame,Complex.add_re,turn_re]
      rcases hs.lt_or_gt with h|h <;>
        simp [asComplex,pole,face,sign_of_neg,sign_of_pos,h,abs_of_neg,abs_of_pos,normal] <;> ring
    rw [frame,Complex.add_im,turn_im]
    rcases hs.lt_or_gt with h|h <;>
      simp [asComplex,pole,face,sign_of_neg,sign_of_pos,h,abs_of_neg,abs_of_pos,normal] <;> ring
  simp only [Supports,abs_mul,abs_of_pos hn,mul_pos_iff_of_pos_left hn] at ht
  intro z hz
  apply ht
  rw [← he,mem_ball,frame_dist hs hd]
  exact hz

end UniqueCFT.Entropy.Repair
end
