module

public import UniqueCFT.Entropy.Loop.Anchor.Parameter
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform short-plate comparison across the physical range of
the loop. The auxiliary radius is independent of both physical
radii and of the angle within the band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Band

open Set Real

variable {ε β u s N : ℝ} (h : Band ε β)
include h

theorem wider (hn : 0 < N) (hs : s ∈ Icc (1/2) 12) (hu : u ∈ Icc (lower ε) (2*lower ε)) :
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
  have hl : ε/32 ≤ s * sin (3*β/4) := by
    linarith only [h.sine_range.1,mul_le_mul_of_nonneg_right hs.1 hm.le]
  have hx : s * sin (3*β/4) ≤ 12*ε :=
    mul_le_mul hs.2 h.sine_range.2 hm.le (by norm_num)
  have hy : s*(1-cos (3*β/4)) ≤ 12*(ε^2/2) :=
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
    linarith only [hu.2,h.range.1,mul_le_mul_of_nonneg_right hs.1 h.positive.le,h.pos]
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

theorem broad (hn : 0 < N) (hs : s ∈ Icc (1/2) 6) (hu : u ∈ Icc (lower ε) (2*lower ε)) :
    ∃ g : Bend, g.Opening β ∧ g.T = N*s ∧ g.d = N*u ∧ g.L = 8*N ∧
      g.L ≤ ratio ε * g.δ :=
  h.wider hn ⟨hs.1,hs.2.trans (by norm_num)⟩ hu

end UniqueCFT.Entropy.Sweep.Anchor.Band
end
