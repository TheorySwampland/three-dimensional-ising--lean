module

public import UniqueCFT.Geometry.Kelvin.Quadratic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform interior and exterior rolling balls and nearest points.
Equality in the triangle inequality fixes the normal at a point of
the displaced distance surface. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Metric

structure BallAt (U : Set ℂ) (p n : ℂ) (a : ℝ) : Prop where
  unit : ‖n‖ = 1
  inside : ball (p - a • n) a ⊆ U
  outside : Disjoint (ball (p + a • n) a) U

variable {U : Set ℂ} {p n z x y : ℂ} {a d : ℝ}

theorem dot_sub_left (v w z : ℂ) : dot (v-w) z = dot v z - dot w z := by
  simp only [dot,map_sub,sub_mul,Complex.sub_re]

theorem dot_smul_left (v z : ℂ) (s : ℝ) : dot (s • v) z = s * dot v z := by
  simp only [dot,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc,
    Complex.re_ofReal_mul]

theorem norm_add_normal_sq (hn : ‖n‖ = 1) (z : ℂ) (s : ℝ) :
    ‖z + s • n‖^2 = ‖z‖^2 + 2*s*dot n z + s^2 := by
  have he := congrArg (fun t => s^2*t^2) hn
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,dot,Complex.mul_re,
    Complex.conj_re,Complex.conj_im] at he ⊢
  linarith only [he]

theorem BallAt.inner_dist (h : BallAt U p n a) (ha : 0 < a) (x : ℂ)
    (hx : 0 < infDist x U) : infDist x U + a ≤ dist x (p-a • n) :=
  (disjoint_ball_ball_iff hx ha).mp (disjoint_ball_infDist.mono_right h.inside)

theorem BallAt.nearest (h : BallAt U p n a) (ha : 0 < a)
    (hx : infDist x U = dist x p) :
    x = p + infDist x U • n := by
  rw [hx]
  rcases (show 0 ≤ dist x p from dist_nonneg).eq_or_lt with h0|hd
  · rw [←h0,zero_smul,add_zero]
    exact dist_eq_zero.mp h0.symm
  have he := h.inner_dist ha x (hx.trans_gt hd)
  rw [hx,dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub,add_sub_right_comm] at he
  have hu := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) ha.le) he 2
  rw [norm_add_normal_sq h.unit] at hu
  have hl : ‖x-p‖ ≤ dot n (x-p) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hu]
  rw [← sub_eq_zero,dist_eq_norm,sub_add_eq_sub_sub,sub_eq_add_neg (x-p),← neg_smul]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) le_rfl,norm_add_normal_sq h.unit]
  linarith only [mul_le_mul_of_nonneg_left hl (norm_nonneg (x-p))]

theorem BallAt.outer_dist (h : BallAt U p n a) (hn : U.Nonempty) (y : ℂ) :
    a ≤ dist y (p+a • n) + infDist y U := by
  obtain ⟨w,hw,he⟩ := exists_mem_closure_infDist_eq_dist hn y
  have hd : closure U ⊆ (ball (p+a • n) a)ᶜ :=
    closure_minimal (disjoint_left.mp h.outside.symm) isOpen_ball.isClosed_compl
  have hv : a ≤ dist w (p+a • n) := le_of_not_gt fun hh => hd hw (mem_ball.mpr hh)
  linarith only [hv,he,dist_triangle_left w (p+a • n) y]

end UniqueCFT.Geometry.Kelvin
end
