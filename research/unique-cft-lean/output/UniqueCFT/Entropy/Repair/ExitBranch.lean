module

public import UniqueCFT.Entropy.Repair.Trap
public import UniqueCFT.Geometry.ArcEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the last contact the positive circle is the retained base.
Its visible arc gives the same local edge as the fourth section.
A smaller disk on the retained arc supplies the global support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Geometry.CapGraph Real Set Metric Sweep.Anchor

variable {G : CapGraph} {g : Bend} {R r N a β φ : ℝ}

private theorem final_angle (ha : Tiny a) (hφ : φ ∈ Icc 0 (1/32)) :
    |angle (n₄ a) + φ| ≤ 1/2 := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hφ.1]
  linarith only [ha.last.bound,ha.small,hφ.2]

private theorem final_x (ha : Tiny a) (hφ : φ ∈ Ioc 0 (1/32)) :
    (n₄ a).1 < (normal (angle (n₄ a)+φ)).1 := by
  have ht := final_angle ha (Ioc_subset_Icc_self hφ)
  have hu : angle (n₄ a)+φ ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith only [(abs_le.mp ht).1,two_le_pi],
      by linarith only [(abs_le.mp ht).2,two_le_pi]⟩
  have hh := strictMonoOn_sin (show angle (n₄ a) ∈ Icc (-(π/2)) (π/2) from arcsin_mem_Icc _)
    hu (lt_add_of_pos_right _ hφ.1)
  exact (congrArg Prod.fst ha.last.chart).symm.trans_lt hh

private theorem final_mark (hp : Patch G (N*R) (N*r) a) :
    N • p₄ R r a = G.T • normal (angle (n₄ a)) := by
  rw [hp.tiny.last.chart,hp.radius,← scale_p₄,FourArc.closure]

private theorem final_edge (hp : Patch G (N*R) (N*r) a) (hφ : φ ∈ Icc 0 (1/32)) :
    G.height (G.T*sin (angle (n₄ a)+φ)) = G.T*cos (angle (n₄ a)+φ) := by
  have hh := final_angle hp.tiny hφ
  have hx : |G.T*sin (angle (n₄ a)+φ)| ≤ G.T/2 := by
    rw [abs_mul,abs_of_pos G.pos]
    linarith only [mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans hh) G.pos.le]
  have hl : (n₄ a).1 ≤ sin (angle (n₄ a)+φ) := by
    rcases hφ.1.eq_or_lt with h|h
    · rw [← h,add_zero]
      exact (congrArg Prod.fst hp.tiny.last.chart).ge
    exact (final_x hp.tiny ⟨h,hφ.2⟩).le
  have hu : G.b ≤ G.T*sin (angle (n₄ a)+φ) := by
    rw [hp.endx,FourArc.closure,← hp.radius,Prod.smul_fst,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hl G.pos.le
  rw [G.rest _ hx (Or.inr hu),diskHeight]
  have he : G.T^2-(G.T*sin (angle (n₄ a)+φ))^2 = (G.T*cos (angle (n₄ a)+φ))^2 := by
    linarith only [congrArg (fun u => G.T^2*u) (sin_sq_add_cos_sq (angle (n₄ a)+φ))]
  rw [he]
  exact sqrt_sq (mul_pos G.pos (UnitSlope.cap_normal hh).2).le

theorem exit_branch (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hp : Patch G (N*R) (N*r) a) (hb : β ≤ 1/32) :
    Branch G N (p₄ R r a) (angle (n₄ a)) (R+2*r) 1 β := by
  have hs : 0 < R+2*r := by linarith only [hR,hr]
  have hx : (N • p₄ R r a).1 = G.b := by rw [← scale_p₄,← hp.endx]
  have hy : G.height (N • p₄ R r a).1 = (N • p₄ R r a).2 := by
    rw [← scale_p₄]
    exact hp.trace _ (Or.inr hp.fourth.graph.finish)
  have ht : |(N • p₄ R r a).1| ≤ G.T/4 := by rw [hx,abs_of_pos G.width]; exact G.short
  refine ⟨hn,hs.ne',Or.inr rfl,hp.tiny.last.bound.trans hp.tiny.small,ht,
    (G.height_range (ht.trans (by linarith only [G.pos]))).1.trans_eq hy,fun φ hφ => ?_⟩
  rw [frame_tip hs.ne' (Or.inr rfl),sign_of_pos hs,one_mul,one_mul,final_mark hp,
    show N*(R+2*r) = G.T by rw [hp.radius]; ring,circleArc,arcEnd,smul_sub,← add_sub_assoc,add_sub_cancel_left]
  exact final_edge hp ⟨hφ.1,hφ.2.trans hb⟩

private theorem final_center (hR : 0 < R) (hr : 0 < r) (hp : Patch G (N*R) (N*r) a)
    (g : Bend) (m : ℝ) :
    frame N (p₄ R r a) (angle (n₄ a)) (R+2*r) 1 (g.localAt (N*|R+2*r|) (pole m)) =
      asComplex ((G.T-m) • normal (angle (n₄ a)+g.α)) := by
  have hs : 0 < R+2*r := by linarith only [hR,hr]
  rw [abs_of_pos hs,show N*(R+2*r) = G.T by rw [hp.radius]; ring,frame,final_mark hp]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,turn_re,turn_im,face,sign_of_pos hs,g.local_re,
      g.local_im,pole,asComplex,normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sin_add,cos_add] <;>
      ring

theorem exit_ready (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hp : Patch G (N*R) (N*r) a) (hg : g.Opening β)
    (h₁ : 2*(g.T/128) ≤ N*R) (h₂ : 2*(g.T/128) ≤ N*r) :
    Ready g G N (p₄ R r a) (angle (n₄ a)) (R+2*r) 1 β := by
  have hs : 0 < R+2*r := by linarith only [hR,hr]
  have hα : g.α ∈ Ioc 0 (1/32) := by
    rw [hg.angle]
    constructor <;> linarith only [hg.positive,hg.small]
  have hu := Up.of_angle (final_angle hp.tiny (Ioc_subset_Icc_self hα))
  have he := hp.exit_interior hu (final_x hp.tiny hα) (by linarith only [g.total]) h₁ h₂
  refine ⟨exit_branch hn hR hr hp hg.small,fun z hz => ?_⟩
  rw [anchored,mem_preimage,localSide,mem_preimage,side,ite_eq_left hs]
  apply he
  rw [mem_ball,← final_center hR hr hp,frame_dist hs.ne' (Or.inr rfl),Bend.localAt,Bend.localAt,
    dist_add_right]
  exact (rotation (Circle.exp (- -g.α))).dist_map z (pole (g.T/128)) |>.trans_lt hz

end UniqueCFT.Entropy.Repair
end
