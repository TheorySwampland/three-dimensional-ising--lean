module

public import UniqueCFT.Lattice.Curve.CrossingWall
public import UniqueCFT.Lattice.Curve.InversionLimit
import Mathlib.Tactic.Linarith

/-! The rectangular separating function after inversion. It excludes
the unbounded exterior, including its possible limiting point at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.CrossingScale

open Set Metric Narrow Geometry.Kelvin

variable {l κ b K ρ : ℝ} {q z e : ℂ} (g : CrossingScale l κ b K ρ)

def reading (q e : ℂ) := pull (g.center q e) (g.wall q e) (-g.a)
def image (q e : ℂ) (A : Set ℂ) := punctured (g.center q e) A
def cut (q e p : ℂ) := inv (p - g.center q e)
def point (q e z : ℂ) := g.center q e + inv z

theorem point_cut (q e p : ℂ) : g.point q e (g.cut q e p) = p := by
  rw [point,cut,inv_inv,add_sub_cancel]

theorem cut_point (q e z : ℂ) : g.cut q e (g.point q e z) = z := by
  rw [cut,point,add_sub_cancel_left,inv_inv]

theorem cut_injective (q e : ℂ) : Function.Injective (g.cut q e) :=
  Function.LeftInverse.injective (g := g.point q e) (g.point_cut q e)

theorem central_dist (q : ℂ) (he : ‖e‖ = 1) : dist (g.center q e) q = g.s := by
  rw [center,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,he,mul_one,
    Real.norm_eq_abs,abs_of_pos g.positive]

theorem reading_continuous (q : ℂ) (he : ‖e‖ = 1) : Continuous (g.reading q e) := by
  have hh : g.center q e ∉ closure (ball q (4*g.a)) := by
    intro h
    have hd := mem_closedBall.mp (closure_ball_subset_closedBall h)
    rw [g.central_dist q he] at hd
    linarith only [hd,g.pole,g.short,g.thin]
  exact pull_continuous (g.wall_continuous q e) isBounded_ball hh (fun _ hz => g.wall_constant he hz)

theorem reading_eq (q e : ℂ) (hz : z ≠ 0) : g.reading q e z = g.wall q e (g.point q e z) :=
  pull_at hz

theorem reading_positive (he : ‖e‖ = 1) {V : Set ℂ}
    (hz : z ∈ closure (g.image q e (V ∩ ball q ρ))) : 0 < g.reading q e z := by
  have hi : V ∩ ball q ρ ⊆ g.region q e :=
    inter_subset_right.trans ((ball_subset_ball g.height).trans
      (axialTube.contains g.radius.le))
  have h₀ : z ≠ 0 := by
    rintro rfl
    exact punctured_point (isBounded_ball.subset inter_subset_right)
      (fun hm => g.point_bound q he (closure_mono hi hm)) hz
  rw [g.reading_eq q e h₀]
  exact g.wall_positive he (closure_mono inter_subset_right (punctured_limit h₀ hz))

theorem reading_negative (he : ‖e‖ = 1)
    (hz : z ∈ closure (g.image q e (closure (g.region q e))ᶜ)) :
    g.reading q e z < 0 := by
  by_cases h₀ : z = 0
  · simp only [h₀,reading,pull,↓reduceIte,neg_neg_iff_pos]
    exact g.length
  rw [g.reading_eq q e h₀]
  exact g.wall_negative he (punctured_limit h₀ hz)

end UniqueCFT.Entropy.Sweep.Curve.CrossingScale
end
