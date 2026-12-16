module

public import UniqueCFT.Geometry.Roll.Linear
public import UniqueCFT.Entropy.Collar.Wing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The entire exterior of the shrinking straight sweep lies in one
thin front wing. The velocity loss offsets the displacement of the
marked contact from the positive-speed sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear.Run

open Set Metric Collar.Chart

variable {R κ h s b K : ℝ} {z : ℂ} (g : Run R κ h)

include g

private theorem support (d : ℂ) (hd : ‖d‖ = 1) (hs : s ∈ Icc 0 h)
    (hz : dist z (d*(s:ℂ)) < live R κ s) :
    (R-s*d.im)*height R z + s*d.im*gap R z + 2*s*R^2*(κ-d.im) <
      2*s*R*d.re*z.re := by
  have hv := (sq_lt_sq₀ dist_nonneg (g.pos hs).le).mpr hz
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,live] at hv
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,sub_zero] at hv
  have hu : d.re^2 + d.im^2 = 1 := by
    have he : Complex.normSq d = 1 := by rw [Complex.normSq_eq_norm_sq,hd,one_pow]
    rw [Complex.normSq_apply] at he
    linarith only [he]
  have hh := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr g.slope_sq.le)
  unfold height gap
  rw [Complex.normSq_apply]
  apply lt_of_mul_lt_mul_left _ g.initial.le
  linarith only [mul_lt_mul_of_pos_left hv (sq_pos_of_pos g.initial),
    mul_nonneg (sq_nonneg R) hh,congrArg (fun a => R^2*s^2*a) hu]

private theorem estimate (d : ℂ) (hd : ‖d‖ = 1)
    (hc : 1/2 ≤ d.im) (hk : d.im < κ) (hs : s ∈ Icc 0 h)
    (hz : dist z (d*(s:ℂ)) < live R κ s) (hp : 0 < height R z) :
    R*(κ-d.im) < d.re*z.re ∧ gap R z ≤ 4*R*d.re*z.re ∧
      height R z ≤ 4*h*d.re*z.re := by
  have he := g.support d hd hs hz
  have hR := g.initial
  have h₁ := mul_le_mul_of_nonneg_right
    (show R/2 ≤ R-s*d.im by
      linarith only [mul_le_of_le_one_right hs.1 (hk.trans g.slope.2).le,hs.2,g.short]) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs.1) (gap_nonneg R z)
  have hh : R/2 * height R z + s*(1/2)*gap R z + 2*s*R^2*(κ-d.im) < 2*s*R*d.re*z.re :=
    by linarith only [h₁,h₂,he]
  have hx := mul_pos (half_pos hR) hp
  have hy := mul_nonneg (mul_nonneg hs.1 (by norm_num : (0:ℝ) ≤ 1/2)) (gap_nonneg R z)
  have hs' : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    linarith only [hh,hx])
  have hu := mul_pos hR (sub_pos.mpr hk)
  have hv := mul_pos (mul_pos two_pos hs')
    (mul_pos hR hu)
  have hw : R*(κ-d.im) < d.re*z.re := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hs' hR).le
    linarith only [hh,hx,hy]
  refine ⟨hw,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hs'
    linarith only [hh,hx,hv]
  apply le_of_mul_le_mul_left _ hR
  have hn := mul_le_mul_of_nonneg_right hs.2 (mul_pos hR (hu.trans hw)).le
  linarith only [hh,hn,hy,hv]

theorem front_of_dist (d : ℂ) (hd : ‖d‖ = 1) (ha : 0 < d.re)
    (hc : 1/2 ≤ d.im) (hk : d.im < κ) (hb : 4*d.re ≤ b) (hK : 1 ≤ K)
    (hh : 4*h*d.re^2 ≤ (κ-d.im)*R) (hs : s ∈ Icc 0 h)
    (hz : dist z (d*(s:ℂ)) < live R κ s) (hp : 0 < height R z) :
    z ∈ Collar.Chart.front R b K (h/R) := by
  obtain ⟨hx,hg,hu⟩ := g.estimate d hd hc hk hs hz hp
  have hr := g.initial
  have hz' := pos_of_mul_pos_right ((mul_pos hr (sub_pos.mpr hk)).trans hx) ha.le
  have hx' : 4*h*d.re ≤ z.re := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hh,hx]
  have he : height R z ≤ gap R z := by
    unfold gap
    linarith only [hu,mul_le_mul_of_nonneg_right hx' hz'.le,sq_nonneg (z.im-R)]
  have hl := mul_le_mul_of_nonneg_right hb (mul_pos hr hz').le
  refine ⟨hp,he.trans (le_mul_of_one_le_left (gap_nonneg R z) hK),by linarith only [hg,hl],?_⟩
  have hq : 0 < b := (mul_pos (by norm_num) ha).trans_le hb
  have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg g.duration hz'.le)
  have hn := mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg g.duration hq.le) hz'.le)
  rw [show h/R * K * (b * (2*R*z.re)) = 2*h*b*z.re*K by field_simp]
  linarith only [hm,hn,hu,hp]

theorem rotated_front (d : ℂ) (hd : ‖d‖ = 1) (ha : 0 < d.re)
    (hc : 1/2 ≤ d.im) (hk : d.im < κ) (hb : 4*d.re ≤ b) (hK : 1 ≤ K)
    (hh : 4*h*d.re^2 ≤ (κ-d.im)*R) (hz : z ∈ swept R κ h) (hout : R < ‖z‖) :
    d*z ∈ Collar.Chart.front R b K (h/R) := by
  obtain ⟨s,hs,hz⟩ := hz
  apply g.front_of_dist d hd ha hc hk hb hK hh hs
  · rw [dist_eq_norm,← mul_sub,norm_mul,hd,one_mul,← dist_eq_norm]
    exact hz
  rw [height,Complex.normSq_eq_norm_sq,norm_mul,hd,one_mul,sub_pos]
  exact (sq_lt_sq₀ g.initial.le (norm_nonneg _)).mpr hout

theorem projection (d : ℂ) (hd : ‖d‖ = 1)
    (hc : 1/2 ≤ d.im) (hk : d.im < κ)
    (hz : z ∈ swept R κ h) (hout : R < ‖z‖) :
    R*(κ-d.im) < d.re*(d*z).re ∧ gap R (d*z) ≤ 4*R*d.re*(d*z).re := by
  obtain ⟨s,hs,hz⟩ := hz
  have hp : 0 < height R (d*z) := by
    rw [height,Complex.normSq_eq_norm_sq,norm_mul,hd,one_mul,sub_pos]
    exact (sq_lt_sq₀ g.initial.le (norm_nonneg _)).mpr hout
  have hx : dist (d*z) (d*(s:ℂ)) < live R κ s := by
    rw [dist_eq_norm,← mul_sub,norm_mul,hd,one_mul,← dist_eq_norm]
    exact hz
  have he := g.estimate d hd hc hk hs hx hp
  exact ⟨he.1,he.2.1⟩

end UniqueCFT.Geometry.Roll.Linear.Run
end
