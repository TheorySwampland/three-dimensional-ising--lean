module

public import UniqueCFT.Entropy.Splice.Station
import Mathlib.Tactic.Linarith

/-! Near either zero of the cut, the support has a quadratic ceiling.
Only the upper zero can meet the open wings. The other station sees
the unmodified disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

def support (g : Bend) (r b L : ℝ) := head g r b ∪ tail g r b L ∪ ball 0 r

variable {g : Bend} {r b L ρ δ : ℝ} {z : ℂ} {j : Bool}

theorem in_cap (hz : z ∈ cap r g.T) :
    z.re^2 + (z.im-r)^2 + 2*g.T*(z.im-r) < 0 := by
  have hu := (sq_lt_sq₀ (dist_nonneg (x := z+pole r) (y := pole g.T))
    g.total.le).mpr hz
  have he := pole_dist (z + pole r) g.T
  simp only [Complex.add_re,Complex.add_im,pole] at he
  unfold pole at hu
  linarith only [hu,he]

namespace Guard
variable (h : Guard g r b)
include h

theorem head_size (hz : z ∈ head g r b) :
    0 < z.re ∧ z.re < r/16 ∧ r/2 < z.im ∧ z.im < r := by
  have he := hz.1.2.2
  have hx : 0 < z.re := pos_of_mul_pos_right (b := z.re)
    (show 0 < b*(2*r)*z.re by
      rw [mul_assoc]
      exact (mul_pos two_pos (gap_pos hz.1.1)).trans he)
    (mul_pos h.size (mul_pos two_pos h.reserve.pos)).le
  have hh := mul_le_mul_of_nonneg_right h.small h.reserve.pos.le
  rw [gap] at he
  have hu := mul_le_mul_of_nonneg_right hh hx.le
  have hs : z.re < r/16 := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [he,hu,sq_nonneg (z.im-r)]
  refine ⟨hx,hs,?_,hz.2.1⟩
  have hv := mul_lt_mul_of_pos_left hs h.reserve.pos
  by_contra! hy
  have hi := pow_le_pow_left₀ (half_pos h.reserve.pos).le
    (show r/2 ≤ r-z.im by linarith only [hy]) 2
  linarith only [hi,he,hu,hv,sq_nonneg z.re,sq_nonneg r]

theorem head_norm (hz : z ∈ head g r b) : ‖z‖ < r + r/16 := by
  obtain ⟨hx,hu,hy,hv⟩ := h.head_size hz
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [abs_of_pos hx,abs_of_pos ((half_pos h.reserve.pos).trans hy)]
  linarith only [hu,hv]

theorem inlet (hz : z ∈ head g r b) : 0 < line r z := by
  obtain ⟨hx,_,hy,_⟩ := h.head_size hz
  exact lt_min (lt_min hx ((half_pos h.reserve.pos).trans hy))
    (by linarith only [h.head_norm hz,h.reserve.pos])

theorem outlet (hz : z ∈ tail g r b L) : line r z < 0 := by
  rcases hz.2 with h₁|h₂|h₃|h₄
  · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
      (by linarith only [h₁,g.radius]))
  · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt h₂.1)
  · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt
      (by linarith only [h₃,h.reserve.pos]))
  exact (min_le_right _ _).trans_lt (by linarith only [h₄,h.reserve.pos])

private theorem disk_bound (hz : z ∈ ball (0:ℂ) r) (j : Bool) :
    cross j z ^ 2 + (along j z-r)^2 + 2*g.T*(along j z-r) < 0 := by
  rw [mem_ball,dist_zero_right] at hz
  have hh : along j z < r := by
    apply lt_of_le_of_lt _ hz
    refine (le_abs_self _).trans ?_
    cases j
    · exact Complex.abs_im_le_norm _
    exact Complex.abs_re_le_norm _
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ g.T-r by linarith only [h.reserve.le,g.total]) (sub_nonpos.mpr hh.le)
  linarith only [ht,(sq_lt_sq₀ (norm_nonneg _) h.reserve.pos.le).mpr hz,components j z]

end Guard

namespace Aperture
variable (h : Aperture g r b L ρ δ)
include h

private theorem head_line (hz : z ∈ head g r b) (hl : |line r z| ≤ 2*ρ) :
    line r z = z.re ∧ z ∈ cap r g.T := by
  obtain ⟨_,hx,hy,_⟩ := h.head_size hz
  have he : line r z = z.re := by
    rw [line,min_eq_left (show z.re ≤ z.im by linarith only [hx,hy,h.reserve.pos]),
      min_eq_left (by linarith only [h.head_norm hz,hx,h.reserve.pos])]
  rw [he] at hl
  exact ⟨he,hz.2.2.resolve_left (by linarith only [(abs_le.mp hl).2,h.small_pad,h.radius])⟩

private theorem tail_line (hz : z ∈ tail g r b L) (hl : |line r z| ≤ 2*ρ) :
    line r z = z.re ∧ z ∈ cap r g.T := by
  obtain ⟨hxy,hn⟩ := le_min_iff.mp (abs_le.mp hl).1
  obtain ⟨hx,hy⟩ := le_min_iff.mp hxy
  rcases hz.2 with h₁|h₂|h₃|h₄
  · linarith only [hx,h₁,h.small_pad,h.radius]
  · have hk : z.im < r := by
      have ht := in_cap h₂.2
      exact lt_of_not_ge fun he => by
        linarith only [ht,sq_nonneg z.re,sq_nonneg (z.im-r),
          mul_nonneg g.total.le (sub_nonneg.mpr he)]
    have hm := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg h₂.1] at hm
    have hu : 0 < z.im := by
      have ht := hz.1.1
      rw [height_norm,sub_pos,sq_lt_sq₀ h.reserve.pos.le (norm_nonneg _)] at ht
      by_contra! he
      rw [abs_of_nonpos he] at hm
      linarith only [ht,hm,hx,hy,h.span,h.radius]
    rw [abs_of_pos hu] at hm
    exact ⟨by rw [line,min_eq_left (h₂.1.trans hu).le,
      min_eq_left (by linarith only [hm,hk,h.reserve.pos])],h₂.2⟩
  · linarith only [hy,h₃,h.span,h.radius]
  linarith only [hn,h₄,h.span,h.radius]

theorem local_cap (hz : z ∈ support g r b L) (hl : |line r z| ≤ 2*ρ) :
    ∃ j, cross j z = line r z ∧ -2*ρ ≤ along j z ∧
      cross j z ^ 2 + (along j z-r)^2 + 2*g.T*(along j z-r) < 0 := by
  have ht : -2*ρ ≤ min z.re z.im :=
    (show -2*ρ ≤ line r z by linarith only [(abs_le.mp hl).1]).trans (min_le_left _ _)
  rcases hz with hz|hz
  · obtain ⟨he,hc⟩ := hz.elim (fun hu => h.head_line hu hl) (fun hv => h.tail_line hv hl)
    exact ⟨false,he.symm,(le_min_iff.mp ht).2,in_cap hc⟩
  have he : line r z = min z.re z.im := by
    rw [line,min_eq_left]
    have hn : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz
    exact (min_le_left _ _).trans (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      (by linarith only [hn]))
  rcases le_total z.re z.im with hx|hx
  · exact ⟨false,(he.trans (min_eq_left hx)).symm,(le_min_iff.mp ht).2,
      h.toGuard.disk_bound hz false⟩
  exact ⟨true,(he.trans (min_eq_right hx)).symm,(le_min_iff.mp ht).1,
    h.toGuard.disk_bound hz true⟩

end Aperture
end UniqueCFT.Entropy.Sweep.Splice
end
