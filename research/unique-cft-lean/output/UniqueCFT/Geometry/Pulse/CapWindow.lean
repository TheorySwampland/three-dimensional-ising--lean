module

public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith

/-! The physical planar window of a flat capped tube. Inside the band
the only omitted points on either side are the two open semicircles
of the boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

def capWindow (a L : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ z.im < a ∧ -capWidth a z.im < z.re ∧ z.re < L + capWidth a z.im}

theorem open_capWindow (a L : ℝ) : IsOpen (capWindow a L) := by
  simp only [capWindow, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem open_below (a : ℝ) : IsOpen (below a) := isOpen_lt Complex.continuous_im continuous_const

theorem open_above (a : ℝ) : IsOpen (above a) := isOpen_lt continuous_const Complex.continuous_im

variable {a L : ℝ} {z : ℂ}

theorem disjoint_capWindow (a L : ℝ) : Disjoint (capWindow a L) (tailWindow a L) := by
  rw [disjoint_left]
  intro z hz ht
  exact ht.2.2.elim hz.2.2.1.not_gt hz.2.2.2.not_gt

private theorem dist_right {d : ℝ} (hd : 0 < d) (z : ℂ) :
    dist z (z + (d : ℂ)) = d := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

private theorem dist_left {d : ℝ} (hd : 0 < d) (z : ℂ) :
    dist z (z - (d : ℂ)) = d := by
  rw [dist_eq_norm,sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

theorem capWindow_eq (a L : ℝ) : capWindow a L = band a ∩ (closure (tailWindow a L))ᶜ := by
  ext z
  constructor
  · intro hz
    refine ⟨⟨hz.1,hz.2.1⟩,?_⟩
    intro hc
    obtain ⟨_,h₁,h₂⟩ := mem_closure_iff.mp hc _ (open_capWindow _ _) hz
    exact disjoint_left.mp (disjoint_capWindow a L) h₁ h₂
  · rintro ⟨⟨h₀,h₁⟩,ht⟩
    refine ⟨h₀,h₁,lt_of_not_ge (fun h => ht ?_),lt_of_not_ge (fun h => ht ?_)⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      refine ⟨z - (↑(ε/2) : ℂ), ?_, (dist_left (half_pos hε) z).trans_lt (half_lt_self hε)⟩
      simp only [tailWindow, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, sub_zero,
        Complex.sub_re, Complex.ofReal_re]
      exact ⟨h₀,h₁,.inl ((sub_lt_self _ (half_pos hε)).trans_le h)⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      refine ⟨z + (↑(ε/2) : ℂ), ?_, (dist_right (half_pos hε) z).trans_lt (half_lt_self hε)⟩
      simp only [tailWindow,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
        Complex.add_re,Complex.ofReal_re]
      exact ⟨h₀,h₁,.inr (h.trans_lt (lt_add_of_pos_right _ (half_pos hε)))⟩

theorem mem_closure_capWindow (hL : 0 ≤ L) (hz : z ∈ band a) (ht : z ∉ tailWindow a L) :
    z ∈ closure (capWindow a L) := by
  have h₁ : -capWidth a z.im ≤ z.re :=
    le_of_not_gt fun h => ht ⟨hz.1,hz.2,.inl h⟩
  have h₂ : z.re ≤ L + capWidth a z.im :=
    le_of_not_gt fun h => ht ⟨hz.1,hz.2,.inr h⟩
  have hw : 0 < capWidth a z.im := Real.sqrt_pos.mpr (mul_pos hz.1 (sub_pos.mpr hz.2))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d := min (ε/2) (capWidth a z.im)
  have hd : 0 < d := lt_min (half_pos hε) hw
  have hb : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hm : d ≤ capWidth a z.im := min_le_right _ _
  rcases h₁.eq_or_lt with he | he
  · refine ⟨z + (d : ℂ), ?_, (dist_right hd z).trans_lt hb⟩
    simp only [capWindow,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
      Complex.add_re,Complex.ofReal_re]
    exact ⟨hz.1,hz.2,by linarith only [he,hd],by linarith only [he,hm,hw,hL]⟩
  rcases h₂.eq_or_lt with hu | hu
  · refine ⟨z - (d : ℂ), ?_, (dist_left hd z).trans_lt hb⟩
    simp only [capWindow,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero,
      Complex.sub_re,Complex.ofReal_re]
    exact ⟨hz.1,hz.2,by linarith only [hu,hm,hw,hL],by linarith only [hu,hd]⟩
  · exact ⟨z,⟨hz.1,hz.2,he,hu⟩,by simpa⟩

theorem Rails.flat_develop (ha : 0 < a) (hL : 0 ≤ L) :
    (Rails.flat ha hL).capped = develop (capWindow a L) := by
  rw [Rails.flat_capped,capWindow_eq]

end UniqueCFT.Geometry.Pulse
end
