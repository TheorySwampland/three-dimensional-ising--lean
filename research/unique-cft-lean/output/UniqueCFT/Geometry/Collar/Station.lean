module

public import UniqueCFT.Geometry.Collar.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support disks are entirely in the part of the conditioning
domain that reaches the outer circle. Their separation is large
compared with the transverse scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Metric Set

def station (t u a : ℝ) (j : Bool) : ℂ := ⟨t*a,if j then u*a else -(u*a)⟩

def anchor (r t u ρ : ℝ) (j : Bool) := station t u (r-ρ) j

def pad (r t u ρ : ℝ) (j : Bool) := ball (anchor r t u ρ j) ρ

variable {s r t η u ρ δ : ℝ} {z : ℂ} {j : Bool}

namespace Sector
variable (g : Sector t u)
include g

theorem norm_station {a : ℝ} (ha : 0 ≤ a) (j : Bool) :
    ‖station t u a j‖ = a := by
  apply (sq_eq_sq₀ (norm_nonneg _) ha).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp only [station,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [congrArg (fun x : ℝ => x * a^2) g.unit]

theorem across_station {a : ℝ} (ha : 0 ≤ a) (j : Bool) :
    across t u (station t u a j) = 0 := by
  have hs := mul_nonneg g.vertical.le ha
  cases j <;> simp only [across,station,Bool.false_eq_true,↓reduceIte,abs_neg,
    abs_of_nonneg hs] <;> ring

end Sector
namespace Size
variable (g : Size s r t η u ρ δ)
include g

theorem offset : 0 < r-ρ := by linarith only [g.tiny,g.width_pos]

theorem norm_anchor (j : Bool) : ‖anchor r t u ρ j‖ = r-ρ := g.norm_station g.offset.le j

theorem across_anchor (j : Bool) : across t u (anchor r t u ρ j) = 0 :=
  g.across_station g.offset.le j

theorem anchor_separation : 32*ρ ≤ dist (anchor r t u ρ false) (anchor r t u ρ true) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  apply le_trans _ (neg_le_abs _)
  simp only [Complex.sub_im,anchor,station,Bool.false_eq_true,↓reduceIte]
  linarith only [g.radial_small,mul_le_mul_of_nonneg_right g.u_le g.width_pos.le,g.width_pos]

theorem pad_across (hz : z ∈ pad r t u ρ j) : |across t u z| < ρ := by
  have he := g.lip z (anchor r t u ρ j)
  rw [g.across_anchor,sub_zero] at he
  exact he.trans_lt hz

theorem pad_base (hz : z ∈ pad r t u ρ j) : z ∈ base s r t η := by
  have he : dist z (anchor r t u ρ j) < ρ := hz
  have hn := (abs_norm_sub_norm_le z (anchor r t u ρ j)).trans_lt
    (show ‖z - anchor r t u ρ j‖ < ρ by rwa [← dist_eq_norm])
  rw [g.norm_anchor,abs_lt] at hn
  have hl : r-2*ρ < ‖z‖ := by linarith only [hn.1]
  have hp : 0 < ‖z‖ := by linarith only [hl,g.tiny,g.width_pos]
  have hu := (Complex.abs_re_le_norm (z - anchor r t u ρ j)).trans_lt
    (show ‖z - anchor r t u ρ j‖ < ρ by rwa [← dist_eq_norm])
  rw [Complex.sub_re,abs_lt] at hu
  change -(ρ) < z.re-t*(r-ρ) ∧ z.re-t*(r-ρ) < ρ at hu
  have hs : |dir z-t| ≤ η/2 := by
    have hc : 4*ρ ≤ η*‖z‖ := by
      linarith only [g.angle_small,mul_le_mul_of_nonneg_left
        (show r/2 ≤ ‖z‖ by linarith only [hl,g.tiny,g.width_pos]) g.width.le,g.width_pos]
    have hd := mul_lt_mul_of_pos_left hn.1 g.horizontal
    have hi := mul_lt_mul_of_pos_left hn.2 g.horizontal
    rw [dir,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith only [hc,hd,hi,hu.1,hu.2,mul_le_mul_of_nonneg_right g.t_le g.width_pos.le]
  change ‖z‖ < edge s r t η z
  rw [g.full hs]
  linarith only [hn.2]

end Size
end UniqueCFT.Geometry.Collar.Band
end
