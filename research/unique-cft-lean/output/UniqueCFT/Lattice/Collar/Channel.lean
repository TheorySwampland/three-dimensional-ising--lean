module

public import UniqueCFT.Lattice.Collar.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both chambers share a single exceptional set of auxiliary radii.
Increasing the two tangent pads closes down the hole strictly. The
common tangency points are outside the central closed disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Metric Set

variable {a r t u ρ σ : ℝ} {z : ℂ} {j : Bool}

namespace Sector
variable (g : Sector t u)
include g

theorem shift_identity (r ρ σ : ℝ) (j : Bool) (z : ℂ) :
    (r-ρ)*(dist z (anchor r t u σ j)^2-σ^2) -
    (r-σ)*(dist z (anchor r t u ρ j)^2-ρ^2) = (σ-ρ)*(‖z‖^2-r^2) := by
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,anchor,station]
  cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    linear_combination (r-ρ)*(r-σ)*(ρ-σ)*g.unit

theorem pad_nesting (hp : 0 < ρ) (hs : ρ < σ) (hr : σ < r) (hz : ‖z‖ < r)
    (hd : z ∈ closedBall (anchor r t u ρ j) ρ) : z ∈ pad r t u σ j := by
  have hi := sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hd) 2)
  have ht := sub_neg.mpr (pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : (2:ℕ) ≠ 0))
  apply mem_ball.mpr
  apply (sq_lt_sq₀ dist_nonneg (hp.trans hs).le).mp
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr (hs.trans hr).le)
  linarith only [g.shift_identity r ρ σ j z,mul_neg_of_pos_of_neg (sub_pos.mpr hs) ht,
    mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hr).le hi]

theorem hole_nesting (hp : 0 < ρ) (hs : ρ < σ) (hr : σ < r) :
    closure (hole r t u σ) ⊆ interior (hole r t u ρ) := by
  let E := ball (0:ℂ) (r-ρ) \ (closedBall (anchor r t u ρ false) ρ ∪
    closedBall (anchor r t u ρ true) ρ)
  have ho : IsOpen E := isOpen_ball.sdiff (isClosed_closedBall.union isClosed_closedBall)
  have he : E ⊆ hole r t u ρ :=
    sdiff_subset_sdiff ball_subset_closedBall
      (union_subset_union ball_subset_closedBall ball_subset_closedBall)
  apply Subset.trans _ (interior_maximal he ho)
  have hi : closure (hole r t u σ) ⊆ closedBall (0:ℂ) (r-σ) :=
    closure_minimal sdiff_subset isClosed_closedBall
  have hj : closure (hole r t u σ) ⊆ (pair r t u σ)ᶜ :=
    closure_minimal (fun _ hz => hz.2) (isOpen_ball.union isOpen_ball).isClosed_compl
  intro z hz
  have hn := mem_closedBall.mp (hi hz)
  rw [dist_zero_right] at hn
  have hh : ‖z‖ < r := by linarith only [hn,hp,hs]
  refine ⟨(hi.trans (closedBall_subset_ball (by linarith only [hs]))) hz,?_⟩
  rintro (h|h)
  · exact hj hz (.inl (g.pad_nesting hp hs hr hh h))
  exact hj hz (.inr (g.pad_nesting hp hs hr hh h))

end Sector
end UniqueCFT.Geometry.Collar.Band
end
