module

public import UniqueCFT.Lattice.Collar.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Increase the aperture and dilate the surrounding geometry at the
same time. The outer frontier and the two tangency points gain room,
but the inner frontier still moves strictly inward. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep.Curve Metric Set

variable {B : Set ℂ} {r t u ρ σ k : ℝ} {z : ℂ} {i j : Bool}

theorem across_dilate (hk : 0 < k) (t u : ℝ) (z : ℂ) :
    across t u (k • z) = k * across t u z := by
  rw [across,across,Complex.smul_im,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_of_pos hk]
  ring

theorem orient_dilate (hk : 0 < k) (t u : ℝ) (z : ℂ) (i : Bool) :
    orient i (across t u (k • z)) = k * orient i (across t u z) := by
  rw [across_dilate hk]
  cases i <;> simp [orient]

namespace Sector
variable (g : Sector t u)
include g

theorem pad_dilate (hp : 0 < ρ) (hr : ρ < r)
    (hk : k ∈ Ioo 0 1) (he : r-σ < k*(r-ρ))
    (hz : z ∈ closure (pad r t u ρ j)) : k • z ∈ pad r t u σ j := by
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  have hw := mul_le_mul_of_nonneg_left hd hk.1.le
  rw [dist_eq_norm] at hw
  have ha : k • anchor r t u ρ j - anchor r t u σ j =
      station t u (k*(r-ρ)-(r-σ)) j := by
    cases j <;> apply Complex.ext <;>
      simp only [anchor,station,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul,Bool.false_eq_true,↓reduceIte] <;> ring
  have hf := dist_triangle (k • z) (k • anchor r t u ρ j) (anchor r t u σ j)
  rw [dist_eq_norm (k • z) (k • anchor r t u ρ j),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hk.1,dist_eq_norm (k • anchor r t u ρ j),ha,
    g.norm_station (sub_nonneg.mpr he.le)] at hf
  exact mem_ball.mpr (by linarith only [hf,hw,mul_lt_of_lt_one_left (hp.trans hr) hk.2])

theorem stage_dilate (hp : 0 < ρ) (hσ : ρ < σ) (hr : σ < r)
    (hi : B ⊆ ball (0:ℂ) r)
    (hc : ∀ k ∈ Ioo (0:ℝ) 1, ∀ z ∈ closure B, k • z ∈ B)
    (hz : z ∈ closure (stage r t u B i ρ)) :
    ((r+ρ)/(r+σ)) • z ∈ stage r t u B i σ := by
  have hn := hp.trans (hσ.trans hr)
  have hq := hp.trans hσ
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr
      (add_lt_add_right hσ _)⟩
  have he : r-σ < k*(r-ρ) := by
    unfold k
    field_simp
    nlinarith only [hσ,hp]
  rw [stage,closure_union] at hz
  rcases hz with ha|hb
  · rw [pair,closure_union] at ha
    exact .inl (ha.elim (fun h => .inl (g.pad_dilate hp (hσ.trans hr) hk he h))
      (fun h => .inr (g.pad_dilate hp (hσ.trans hr) hk he h)))
  have h₁ : z ∈ closure B := closure_mono (inter_subset_left.trans sdiff_subset) hb
  have h₂ : r-ρ ≤ ‖z‖ := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm) hb
    exact fun _ hh => (not_le.mp (by simpa [mem_closedBall] using hh.1.2)).le
  have h₃ : 0 ≤ orient i (across t u z) := by
    apply closure_minimal _ (isClosed_le continuous_const (cont_across t u i)) hb
    exact fun w h => (show 0 < orient i (across t u w) from h.2).le
  have hb' := hc k hk z h₁
  have hr' : r-σ < ‖k • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
    exact he.trans_le (mul_le_mul_of_nonneg_left h₂ hk.1.le)
  have hx : 0 ≤ orient i (across t u (k • z)) := by
    rw [orient_dilate hk.1]
    exact mul_nonneg hk.1.le h₃
  rcases hx.eq_or_lt with hx|hx
  · exact .inl (g.shell_axis (z := k • z) hr hr' (by simpa only [mem_ball,dist_zero_right] using hi hb')
      (by cases i <;> simpa [orient] using hx.symm))
  exact .inr ⟨⟨hb',by rwa [mem_closedBall,dist_zero_right,not_le]⟩,hx⟩

end Sector
end UniqueCFT.Geometry.Collar.Band
end
