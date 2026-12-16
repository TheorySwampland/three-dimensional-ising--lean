module

public import UniqueCFT.Geometry.Pulse.Short.AnnularSection
import Mathlib.Tactic.Linarith

/-! Simultaneous strict perturbation of two concentric boxes. Increasing
the inner width contracts the annular window. Before translating back,
the lower side moves in the same direction as the other outer sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

def innerScore (z : ℂ) := max |z.re| (2*|z.im|)

def frameScore (u : ℝ) (z : ℂ) :=
  max (max ((|z.re| - 96*u)/2) (z.im - 96*u))
    (max (-z.im) (min (-|z.re|) (-z.im/2)))

def scoreSet (F : ℂ → ℝ) (r : ℝ) := {z | F z < r}

theorem innerScore_continuous : Continuous innerScore := by unfold innerScore; fun_prop

theorem frameScore_continuous (u : ℝ) : Continuous (frameScore u) := by
  unfold frameScore
  fun_prop

variable {F : ℂ → ℝ} {r s w W u : ℝ}

theorem scoreSet_open (h : Continuous F) (r : ℝ) : IsOpen (scoreSet F r) :=
  isOpen_lt h continuous_const

theorem scoreSet_mono (F : ℂ → ℝ) : Monotone (scoreSet F) :=
  fun _ _ h _ hz => lt_of_lt_of_le hz h

theorem scoreSet_strict (h : Continuous F) (hrs : r < s) :
    closure (scoreSet F r) ⊆ scoreSet F s :=
  (closure_minimal (s := scoreSet F r) (t := {z | F z ≤ r})
    (fun z hz => (show F z < r from hz).le) (isClosed_le h continuous_const)).trans
      (fun _ hz => lt_of_le_of_lt hz hrs)

theorem innerScore_shift (w : ℝ) :
    (fun z => z + (⟨0,-w/2⟩ : ℂ)) ⁻¹' scoreSet innerScore w = box w := by
  ext z
  simp only [mem_preimage,scoreSet,innerScore,mem_ofPred_eq,Complex.add_re,Complex.add_im,
    add_zero,max_lt_iff,abs_lt,box,rectangle,mem_Ioo]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ := (abs_lt.mp (show |z.im + -w/2| < w/2 by linarith only [h₂]))
    exact ⟨h₁,by linarith only [h₃.1],by linarith only [h₃.2]⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have h₄ : |z.im + -w/2| < w/2 := abs_lt.mpr
      ⟨by linarith only [h₂],by linarith only [h₃]⟩
    exact ⟨h₁,by linarith only [h₄]⟩

theorem frameScore_shift (u : ℝ) (hw : 0 < w) :
    (fun z => z + (⟨0,w⟩ : ℂ)) ⁻¹' scoreSet (frameScore u) (-w) =
      box (96*u - 2*w) \ closure (box w) := by
  ext z
  rw [mem_sdiff,box_closed hw]
  simp only [mem_preimage,scoreSet,frameScore,mem_ofPred_eq,Complex.add_re,Complex.add_im,
    add_zero,max_lt_iff,min_lt_iff,box,rectangle,mem_Ioo,mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨⟨abs_lt.mp (by linarith only [h₁]),by linarith only [h₃],by linarith only [h₂]⟩,?_⟩
    rintro ⟨hu,_,hv⟩
    rcases h₄ with h|h
    · linarith only [hu,h]
    · linarith only [hv,h]
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    have he := abs_lt.mpr h₁
    refine ⟨⟨by linarith only [he],by linarith only [h₃]⟩,by linarith only [h₂],?_⟩
    by_contra! hn
    exact h₄ ⟨by linarith only [hn.1],h₂.le,by linarith only [hn.2]⟩

theorem frame_nonempty (hw : 0 < w) (hW : w < W) :
    (box W \ closure (box w)).Nonempty := by
  obtain ⟨t,ht,h⟩ := nonempty_Ioo.mpr hW
  refine ⟨⟨0,t⟩,⟨⟨neg_lt_zero.mpr (hw.trans hW),hw.trans hW⟩,hw.trans ht,h⟩,?_⟩
  rw [box_closed hw]
  exact fun hz => ht.not_ge hz.2.2

end UniqueCFT.Geometry.Pulse.Short
end
