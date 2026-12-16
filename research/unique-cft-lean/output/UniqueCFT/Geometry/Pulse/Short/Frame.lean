module

public import UniqueCFT.Geometry.Pulse.Short.Room
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same Taylor inequalities used on the active rail also control
the planar tails. Comparing the tangent with the flat remote value
bounds the tilt times the tail normal coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L ρ s x B : ℝ} {i : Rails a L}

private theorem shear_bound {d q : ℝ} (hp : 0 < ρ) (hs : 0 < s)
    (hd : ρ ≤ |d|) (hq : 0 < q) (hu : q ≤ ρ^2/(128*s))
    (hb : |2*B*d| ≤ 16*s*(d/ρ)^2) :
    |d| ≤ 2*|d+B*q| := by
  rw [abs_mul,abs_mul,abs_of_pos two_pos,div_pow,← sq_abs d] at hb
  have hd' : 0 < |d| := hp.trans_le hd
  have hm : 2*|B| *ρ^2 ≤ 16*s*|d| := by
    apply le_of_mul_le_mul_right _ hd'
    rw [← mul_div_assoc] at hb
    have he := (le_div_iff₀ (sq_pos_of_pos hp)).mp hb
    linarith only [he]
  have he : 2*|B| *q ≤ |d| := by
    have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*|B| by positivity)
    refine hv.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_nonneg hs.le hd'.le]
  have hv := abs_sub (d+B*q) (B*q)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hq] at hv
  linarith only [he,hv]

private theorem remote_bound {d : ℝ} (hp : 0 < ρ) (hs : 0 < s) (hd : ρ ≤ |d|) :
    4*s*(|d|/ρ + (d/ρ)^2) ≤ 8*s*(d/ρ)^2 := by
  have h : 1 ≤ |d|/ρ := (one_le_div hp).mpr hd
  have he := mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 2 ≠ 0)) hs.le
  rw [div_pow, sq_abs, ← div_pow] at he
  linarith only [he]

theorem frame_of_tangent (hp : 0 < ρ) (hs : ρ ≤ s) (hx : ρ ≤ x) (hy : x ≤ L-ρ)
    (ht : ∀ y, |i.g y - i.g x - 2*B*(y-x)| ≤ 4*s*(|y-x|/ρ + ((y-x)/ρ)^2))
    (hf : ∀ y, y ∉ Ioo 0 L → |i.g x| ≤ 4*s*(|y-x|/ρ + ((y-x)/ρ)^2)) :
    FrameBound i 128 ρ s x B := by
  have ht' := hp.trans_le hs
  refine ⟨fun y => (ht y).trans ?_, ?_⟩
  · gcongr
    norm_num
  intro z hz hq
  have hw : 0 ≤ capWidth a z.im := Real.sqrt_nonneg _
  have ha : z.re ∉ Ioo 0 L ∧ ρ ≤ |z.re-x| := by
    rcases hz.2.2 with h | h
    · exact ⟨fun hu => by linarith only [hu.1,h,hw], le_trans (by linarith only [hx,h,hw])
        (neg_le_abs _)⟩
    · exact ⟨fun hu => by linarith only [hu.2,h,hw], le_trans (by linarith only [hy,h,hw])
        (le_abs_self _)⟩
  have he := remote_bound hp ht' ha.2
  have hm := (ht z.re).trans he
  rw [i.g_out _ ha.1] at hm
  have hb : |2*B*(z.re-x)| ≤ 16*s*((z.re-x)/ρ)^2 := by
    have h₁ := abs_le.mp ((hf z.re ha.1).trans he)
    have h₂ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.2],by linarith only [h₁.1,h₂.1]⟩
  have hd := shear_bound hp ht' ha.2 hz.1 hq hb
  refine ⟨by linarith only [hd,ha.2,hp],?_⟩
  have hu : z.im ≤ s := by
    refine hq.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le hs 2,sq_nonneg s]
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [mul_pow,sq_abs,sq_abs] at hd'
  have hv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd' (sq_nonneg ρ)) ht'.le
  rw [mul_div_assoc,← div_pow,← div_pow] at hv
  have hz' := mul_nonneg (sq_nonneg B) hz.1.le
  linarith only [hv,hu,hz',(abs_le.mp hm).2,ht',
    mul_nonneg ht'.le (sq_nonneg ((z.re-x+B*z.im)/ρ))]

theorem cap_of_gap (hp : 0 < ρ) (hx : ρ ≤ x) (hy : x ≤ L-ρ)
    (hg : ∀ y, |y-x| ≤ ρ/128 → ∀ u, s/128 ≤ i.k u - i.g y + (y-u)^2/a)
    (y : ℝ) (hm : |y-x| ≤ ρ/128) (z : ℂ) (hz : z ∈ tailWindow a L) :
    s/128 ≤ z.im - i.g y + (y-z.re)^2/z.im := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hm
  have h : y ∈ Ioo 0 L := ⟨by linarith only [h₀,hp,hx], by linarith only [h₁,hp,hy]⟩
  obtain ⟨u,hu,he⟩ := cap_margin hz h
  have hi := hg y hm u
  rw [i.k_out _ hu] at hi
  have hd : z.im * ((y-u)^2/a) ≤ (y-u)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ i.pos,mul_comm _ a]
    exact mul_le_mul_of_nonneg_right hz.2.1.le (sq_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ hz.1]
  linarith only [mul_le_mul_of_nonneg_left hi hz.1.le,he,hd]

end UniqueCFT.Geometry.Pulse.Short
end
