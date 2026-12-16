module

public import UniqueCFT.Geometry.Pulse.NotchBox
public import UniqueCFT.Geometry.Pulse.NotchPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative separation of the local rectangle from the second
rail, the two caps, and the non-flat part of the first rail. The
tilt can be arbitrarily shallow, independently of the final perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}

theorem NotchInterval.diameter (w : NotchInterval i j β) : 1024*β ≤ a := by
  have h := w.margin 0 0
  simpa only [i.g_out 0 (by simp),i.k_out 0 (by simp),sub_zero,
    sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] using h

namespace NotchBox

variable (o : NotchBox s) {z y : ℂ}

theorem coord (hz : z ∈ o.window) :
    0 < s.r*z.im ∧ s.r*z.im ≤ s.r^2*(72*β) ∧ s.r*z.im < 72*β ∧
      0 < z.im/s.r ∧ z.im/s.r < 72*β ∧
      z.re ∈ Ioo (w.b+w.m) (w.d-w.m) := by
  obtain ⟨hh,hl,hu⟩ := o.range hz
  have hr := s.positive
  have hd := w.positive
  have he : s.r*z.im ≤ s.r^2*(72*β) := by
    linarith only [mul_le_mul_of_nonneg_left hu.le hr.le]
  have hk : s.r^2 < 1 := by simpa using pow_lt_pow_left₀ s.shallow hr.le (by decide : 2 ≠ 0)
  exact ⟨mul_pos hr hl,he,he.trans_lt (by
    linarith only [mul_lt_mul_of_pos_right hk hd]),div_pos hl hr,
    (div_lt_iff₀ hr).mpr (by linarith only [hu]),hh⟩

theorem transverse (hz : z ∈ o.window) : z.re ∈ Icc w.b w.d := by
  obtain ⟨hx,hy⟩ := (o.range hz).1
  exact ⟨by linarith only [hx,w.buffer],by linarith only [hy,w.buffer]⟩

theorem apart_squared (hz : z ∈ o.window) {x : ℝ} (hx : x ∉ Icc w.b w.d) :
    w.m^2 ≤ (z.re - x)^2 := by
  rw [← sq_abs (z.re-x)]
  apply pow_le_pow_left₀ w.buffer.le
  obtain ⟨hl,hr⟩ := (o.range hz).1
  rcases not_and_or.mp hx with h | h
  · exact le_trans (by linarith only [hl,h]) (le_abs_self _)
  · exact le_trans (by linarith only [hr,h]) (neg_le_abs _)

theorem upper_margin (hz : z ∈ o.window) {x : ℝ} (hx : i.g x ≠ w.c) :
    w.m^2 / 2 ≤ (s.r*z.im)*(z.im/s.r - |i.g x-w.c|) + (z.re-x)^2 := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := o.coord hz
  have he := o.apart_squared hz (fun h => hx (w.flat_at h))
  have hm := (mul_le_mul_of_nonneg_right h₂ (abs_nonneg (i.g x-w.c))).trans_lt (s.margin x)
  linarith only [he,hm,mul_pos h₁ h₃]

theorem lower_margin (hz : z ∈ o.window) (x : ℝ) :
    β^2 ≤ Slice.square (tilt s.positive w.c (plane z)) (a,x,i.k x) := by
  obtain ⟨h₁,_,h₂,_,h₃,_⟩ := o.coord hz
  have hβ := w.positive
  have hgap := w.margin z.re x
  rw [w.flat_at (o.transverse hz)] at hgap
  have ha : β ≤ a-s.r*z.im := by linarith only [w.diameter,h₂,hβ]
  have hv : β ≤ i.k x - (z.im/s.r+w.c) + (z.re-x)^2/a := by
    linarith only [hgap,h₃,hβ]
  have he := mul_le_mul ha hv hβ.le (hβ.le.trans ha)
  have hd : (a-s.r*z.im)*((z.re-x)^2/a) ≤ (z.re-x)^2 := by
    rw [← mul_div_assoc, div_le_iff₀ i.pos,mul_comm _ a]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ h₁.le) (sq_nonneg _)
  simp only [Slice.square,tilt_apply,plane]
  linarith only [hd,he]

theorem tail_margin (hz : z ∈ o.window) (hy : y ∈ tailWindow a L) :
    min (w.m^2/2) (a*β) ≤ Slice.square (tilt s.positive w.c (plane z)) (plane y) := by
  obtain ⟨h₁,h₂,_,h₃,h₄,hl,hr⟩ := o.coord hz
  obtain ⟨he,he'⟩ := w.ends
  have hβ := w.positive
  have hm := w.buffer
  have hx : (z.re - y.re)^2 ≥ w.m^2 :=
    o.apart_squared hz (by
      have hp : 0 ≤ capWidth a y.im := Real.sqrt_nonneg _
      rintro ⟨hu,hv⟩
      rcases hy.2.2 with h | h <;> linarith only [h,hp,he,he',hu,hv])
  simp only [Slice.square,tilt_apply,plane]
  rcases le_total (z.im/s.r+w.c) y.im with hle | hge
  · have hb : y.im - (z.im/s.r+w.c) ≤ a + |w.c| + 72*β := by
      linarith only [hy.2.1,neg_le_abs w.c,h₃,hβ]
    have hu := mul_le_mul h₂ hb (sub_nonneg.mpr hle) (h₁.le.trans h₂)
    exact (min_le_left _ _).trans (by linarith only [hx,hu,s.tail,mul_nonneg hy.1.le (sub_nonneg.mpr hle)])
  obtain ⟨e,hout,hb⟩ := cap_margin hy (w.flat (o.transverse hz)).1
  have he₀ : (z.re-e)^2 ≥ w.m^2 := o.apart_squared hz
    (fun h => hout (w.flat h).1)
  have hg := w.margin z.re e
  rw [w.flat_at (o.transverse hz),i.k_out _ hout] at hg
  have hu := mul_le_mul_of_nonneg_left hg i.pos.le
  rw [mul_add,mul_div_cancel₀ _ i.pos.ne'] at hu
  let D := min (w.m^2/2) (a*β)
  have hd : D ≤ (z.re-e)^2 := (min_le_left _ _).trans
    (by linarith only [he₀,sq_nonneg w.m])
  have hd' : D ≤ a*(a-(z.im/s.r+w.c)) + (z.re-e)^2 :=
    (min_le_right _ _).trans (by linarith only [hu,mul_lt_mul_of_pos_left h₄ i.pos,mul_pos i.pos hβ])
  have hq := sub_nonneg.mpr hy.2.1.le
  apply le_of_mul_le_mul_left _ i.pos
  linarith only [mul_le_mul_of_nonneg_left hd hq,mul_le_mul_of_nonneg_left hd' hy.1.le,
    mul_le_mul_of_nonneg_left hb i.pos.le,
    mul_nonneg i.pos.le (mul_nonneg h₁.le (sub_nonneg.mpr hge))]

end NotchBox
end UniqueCFT.Geometry.Pulse
end
