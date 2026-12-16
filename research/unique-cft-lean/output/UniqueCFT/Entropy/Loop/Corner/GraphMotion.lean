module

public import UniqueCFT.Entropy.Loop.Corner.GraphSupport
public import UniqueCFT.Entropy.Loop.ForceSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rigid motion takes the isolated shoulder to its centered graph.
The same coordinates identify the sampled boundary point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set

variable {s β y : ℝ}

theorem support_align (s β θ : ℝ) (z : ℂ) :
    support s θ z = cos (θ-β/2) * (-(align s β z).re) +
      sin (θ-β/2) * (-(align s β z).im) := by
  rw [support,align_re,align_im,cos_sub,sin_sub]
  linarith only [congrArg (fun t => t * (cos θ * (z.im+s) - sin θ * z.re))
    (sin_sq_add_cos_sq (β/2))]

private theorem centered_contact (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (z : ℂ) :
    ∃ θ ∈ Icc 0 β, 0 < cos (θ-β/2) ∧ support s θ z =
      s - cos (θ-β/2) * ((align s β z).re + profile s β (-(align s β z).im)) := by
  obtain ⟨α,ha,he⟩ := profile_contact hs hb (-(align s β z).im)
  refine ⟨α+β/2,⟨by linarith only [ha.1],by linarith only [ha.2]⟩,?_⟩
  rw [support_align,add_sub_cancel_right]
  exact ⟨(half_cos_pos hb).trans_le (normal_cos hb ha),by linarith only [he]⟩

theorem align_mem (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (z : ℂ) :
    align s β z ∈ graph s β ↔ z ∈ left s β := by
  rw [mem_left_iff_support s z (corner_angle hb)]
  change -profile s β (-(align s β z).im) < (align s β z).re ↔ _
  constructor
  · intro hz θ ht
    have ha : θ-β/2 ∈ Icc (-(β/2)) (β/2) :=
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hp := (half_cos_pos hb).trans_le (normal_cos hb ha)
    rw [support_align]
    exact (add_lt_add_left (mul_lt_mul_of_pos_left (neg_lt.mp hz) hp) _).trans_le
      (profile_support hs hb ha _)
  intro h
  obtain ⟨θ,ht,hp,he⟩ := centered_contact hs hb z
  have hx := h θ ht
  rw [he] at hx
  have hg := pos_of_mul_pos_right
    (show 0 < cos (θ-β/2) * ((align s β z).re + profile s β (-(align s β z).im)) by
      linarith only [hx]) hp.le
  linarith only [hg]

private theorem point_support (s : ℝ) (hb : β ∈ Ioo 0 (π/2)) (hy : 0 < y)
    {θ : ℝ} (ht : θ ∈ Icc 0 β) : support s θ (-point s β y) ≤ s := by
  by_contra! h
  let ε := (support s θ (-point s β y) - s) / 2
  have hp : 0 < ε := half_pos (sub_pos.mpr h)
  have he : -point s β y + (ε : ℂ) ∈ left s β := by
    simp [point,left,hy,hp]
  have hk := (mem_left_iff_support _ _ (corner_angle hb)).mp he θ ht
  have hh : support s θ (-point s β y + (ε : ℂ)) =
      support s θ (-point s β y) - sin θ * ε := by
    rw [support,support,Complex.add_re,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re]
    ring
  rw [hh] at hk
  have hl := mul_le_of_le_one_left hp.le (sin_le_one θ)
  unfold ε at hk hl
  linarith only [hk,hl,h]

theorem align_point (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hy : 0 < y) :
    align s β (-point s β y) = Complex.mk (-profile s β (depth s β y)) (-(depth s β y)) := by
  let z := -point s β y
  have hi : (align s β z).im = -depth s β y := by
    rw [align_im]
    simp [z,point,depth]
    ring
  refine Complex.ext ?_ hi
  have hn : z ∉ left s β := by simp [z,point,left]
  rw [← align_mem hs hb] at hn
  change ¬ -profile s β (-(align s β z).im) < (align s β z).re at hn
  obtain ⟨θ,ht,hp,he⟩ := centered_contact hs hb z
  have hx : support s θ z ≤ s := point_support s hb hy ht
  rw [he] at hx
  have hk := nonneg_of_mul_nonneg_right
    (show 0 ≤ cos (θ-β/2) * ((align s β z).re + profile s β (-(align s β z).im)) by
      linarith only [hx]) hp
  rw [hi,neg_neg] at hk hn
  change (align s β z).re = -profile s β (depth s β y)
  exact le_antisymm (le_of_not_gt hn) (by linarith only [hk])

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
