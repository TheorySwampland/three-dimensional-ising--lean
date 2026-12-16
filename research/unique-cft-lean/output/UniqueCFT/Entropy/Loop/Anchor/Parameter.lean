module

public import UniqueCFT.Entropy.Loop.Anchor.Tip
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical choices for a whole fixed band. The comparison disk
radius may be chosen anywhere in an interval independent of the two
physical radii. Its guard and arm length stay fixed throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real

def lower (ε : ℝ) := ε/16384
def buffer (ε : ℝ) := (lower ε)^2 / 16
def ratio (ε : ℝ) := 8 / buffer ε
def rate (ε : ℝ) := 1 - cos (ε/16)

structure Band (ε β : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/1048576
  range : β ∈ Icc (ε/4) ε

variable {ε β u s N : ℝ}

theorem lower_pos (he : 0 < ε) : 0 < lower ε := div_pos he (by norm_num)

theorem buffer_pos (he : 0 < ε) : 0 < buffer ε :=
  div_pos (sq_pos_of_pos (lower_pos he)) (by norm_num)

theorem ratio_pos (he : 0 < ε) : 0 < ratio ε := div_pos (by norm_num) (buffer_pos he)

theorem rate_pos (he : 0 < ε) (hh : ε ≤ 1/1048576) : 0 < rate ε := by
  have h := strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩
    ⟨div_nonneg he.le (by norm_num : (0:ℝ) ≤ 16), by linarith only [pi_gt_three,hh]⟩
    (by positivity : 0 < ε/16)
  rw [cos_zero] at h
  exact sub_pos.mpr h

namespace Band

variable (h : Band ε β)
include h

theorem positive : 0 < β := by linarith only [h.pos,h.range.1]

theorem small_angle : β ≤ 1/32 := by linarith only [h.small,h.range.2]

theorem angle : 0 < 3*β/4 ∧ 3*β/4 ≤ ε :=
  ⟨by linarith only [h.positive],by linarith only [h.positive,h.range.2]⟩

theorem sine_range : ε/16 ≤ sin (3*β/4) ∧ sin (3*β/4) ≤ ε := by
  have he : 3*β/4 ≤ 1 := by linarith only [h.angle.2,h.small]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.angle.1.le he 2) h.angle.1.le
  exact ⟨by linarith only [hu,sin_ge_sub_cube h.angle.1.le,h.range.1,h.pos],
    (sin_le h.angle.1.le).trans h.angle.2⟩

theorem cosine_range : 0 < 1-cos (3*β/4) ∧ 1-cos (3*β/4) ≤ ε^2/2 := by
  have hh := strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩
    ⟨h.angle.1.le,by linarith only [pi_gt_three,h.angle.2,h.small]⟩ h.angle.1
  rw [cos_zero] at hh
  exact ⟨sub_pos.mpr hh,by linarith only [pow_le_pow_left₀ h.angle.1.le h.angle.2 2,
    one_sub_sq_div_two_le_cos (x := 3*β/4)]⟩

theorem speed {g : Bend} (hg : g.Opening β) {φ : ℝ} (hφ : φ ∈ Ioo 0 (β/2)) :
    rate ε ≤ g.speed φ :=
  le_trans (sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi
    (by linarith only [h.pos] : 0 ≤ ε/16)
    (by linarith only [h.small_angle,pi_gt_three] : β/4 ≤ π)
    (by linarith only [h.range.1])) 1) (hg.speed_lower hφ)

theorem choose (hn : 0 < N) (hs : s ∈ Icc 1 4) (hu : u ∈ Icc (lower ε) (2*lower ε)) :
    ∃ g : Bend, g.Opening β ∧ g.T = N*s ∧ g.d = N*u ∧ g.L = 8*N ∧
      g.L ≤ ratio ε * g.δ := by
  have hr : 0 < s := by linarith only [hs.1]
  have ht := mul_pos hn hr
  have he := lower_pos h.pos
  have hd := he.trans_le hu.1
  have hb := buffer_pos h.pos
  have hm : 0 < sin (3*β/4) := lt_of_lt_of_le (by linarith only [h.pos]) h.sine_range.1
  have hc : 0 < cos (3*β/4) := cos_pos_of_mem_Ioo ⟨by linarith only [h.angle.1,pi_pos],
    by linarith only [h.angle.2,h.small,pi_gt_three]⟩
  have hl : ε/16 ≤ s * sin (3*β/4) :=
    h.sine_range.1.trans (le_mul_of_one_le_left hm.le hs.1)
  have hx : s * sin (3*β/4) ≤ 4*ε :=
    mul_le_mul hs.2 h.sine_range.2 hm.le (by norm_num)
  have hy : s*(1-cos (3*β/4)) ≤ 4*(ε^2/2) :=
    mul_le_mul hs.2 h.cosine_range.2 h.cosine_range.1.le (by norm_num)
  have hc₁ : 48*u ≤ s*sin (3*β/4) := by
    unfold lower at hu
    linarith only [hu.2,hl,h.pos]
  have hc₂ : 8*(s*(1-cos (3*β/4))) ≤ u := by
    unfold lower at hu
    linarith only [hu.1,hy,mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]
  have hc₃ : s*sin (3*β/4) + 12*u ≤ 8 := by
    unfold lower at hu
    linarith only [hx,hu.2,h.small]
  have hc₄ : 16*buffer ε ≤ u := by
    have he' : lower ε ≤ 1 := by unfold lower; linarith only [h.small]
    rw [buffer]
    linarith only [mul_le_of_le_one_left he.le he',hu.1]
  have hc₅ : s * buffer ε ≤ u^2 := by
    have hh := mul_le_mul_of_nonneg_right hs.2 hb.le
    unfold buffer at hh ⊢
    linarith only [hh,pow_le_pow_left₀ he.le hu.1 2,sq_nonneg u]
  have hc₆ : 256*u ≤ s*β := by
    unfold lower at hu
    linarith only [hu.2,h.range.1,le_mul_of_one_le_left h.positive.le hs.1,h.pos]
  let g : Bend := {
    X := N*s*sin (3*β/4)
    Y := N*s*(1-cos (3*β/4))
    d := N*u
    δ := N*buffer ε
    L := 8*N
    pos := mul_pos hn hb
    thin := by linarith only [mul_le_mul_of_nonneg_left hc₄ hn.le]
    wide := mul_pos ht hm
    high := mul_pos ht h.cosine_range.1
    short := by linarith only [mul_le_mul_of_nonneg_left hc₂ hn.le]
    length := by linarith only [mul_le_mul_of_nonneg_left hc₃ hn.le]
    T := N*s
    α := 3*β/4
    span := rfl
    rise := rfl
    total := ht
    sine := hm
    cosine := hc
    narrow := by linarith only [mul_le_mul_of_nonneg_left hc₁ hn.le]
    flat := by linarith only [mul_le_mul_of_nonneg_left h.sine_range.2 ht.le,
      mul_le_mul_of_nonneg_left h.small ht.le,ht]
    buffer := by linarith only [mul_le_mul_of_nonneg_left hc₅ (sq_nonneg N)] }
  refine ⟨g,⟨h.positive,h.small_angle,rfl,?_⟩,rfl,rfl,rfl,?_⟩
  · change 256*(N*u) ≤ N*s*β
    linarith only [mul_le_mul_of_nonneg_left hc₆ hn.le]
  change 8*N ≤ 8 / buffer ε * (N*buffer ε)
  exact le_of_eq (by field_simp)

end Band
end UniqueCFT.Entropy.Sweep.Anchor
end
