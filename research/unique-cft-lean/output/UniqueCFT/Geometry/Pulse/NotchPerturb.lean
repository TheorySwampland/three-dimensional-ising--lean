module

public import UniqueCFT.Geometry.Pulse.NotchBox
import Mathlib.Tactic.Linarith

/-! Strictly nested planar cores. Before the final translation all
sides move with the same parameter. For the rectangular hole the two
vertical sides move towards one another. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β}

namespace NotchScale

variable (s : NotchScale w)

def score (z : ℂ) : ℝ :=
  max (max (w.b+2*w.m-z.re) (z.re-(w.d-2*w.m)))
    (max (max (-z.im) (z.im-64*(s.r*β)))
      (min (min (z.re-(w.b+5*w.m)) (w.d-5*w.m-z.re)) (2*(s.r*β)-z.im)))

def rawCore (t : ℝ) : Set ℂ := {z | s.score z < t}

theorem score_continuous : Continuous s.score := by
  unfold score
  fun_prop

theorem raw_open (t : ℝ) : IsOpen (s.rawCore t) :=
  isOpen_lt s.score_continuous continuous_const

theorem raw_strict {u t : ℝ} (h : u < t) : closure (s.rawCore u) ⊆ s.rawCore t :=
  (closure_minimal (show s.rawCore u ⊆ {z | s.score z ≤ u} from fun z hz =>
      (show s.score z ≤ u from (show s.score z < u from hz).le))
    (isClosed_le s.score_continuous continuous_const)).trans (fun z hz => (show s.score z ≤ u from hz).trans_lt h)

theorem raw_mono : Monotone s.rawCore := fun _ _ h _ hz => lt_of_lt_of_le hz h

theorem raw_bounded (t : ℝ) : Bornology.IsBounded (s.rawCore t) := by
  have hk := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := w.b+2*w.m-t) (b := w.d-2*w.m+t)).prod
      (isCompact_Icc (a := -t) (b := 64*(s.r*β)+t)))
  apply hk.isBounded.subset
  intro z hz
  change z.re ∈ Icc _ _ ∧ z.im ∈ Icc _ _
  simp only [rawCore,mem_ofPred_eq,score,max_lt_iff] at hz
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := hz
  exact ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,
    ⟨by linarith only [h₃],by linarith only [h₄]⟩⟩

end NotchScale

theorem NotchBox.preimage_rawCore {s : NotchScale w} (o : NotchBox s) :
    (fun z => z + (⟨0,-o.t⟩ : ℂ)) ⁻¹' s.rawCore o.t = o.core := by
  ext z
  simp only [NotchScale.rawCore,NotchScale.score,mem_preimage,mem_ofPred_eq,
    Complex.add_re,Complex.add_im,add_zero,max_lt_iff,min_lt_iff,
    NotchBox.core,mem_sdiff,o.closed_opening,NotchBox.window,rectangle,
    mem_Ioo,mem_Icc,NotchBox.left,NotchBox.right,NotchBox.start,NotchBox.stop,NotchBox.depth]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h⟩
    refine ⟨⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,
      ⟨by linarith only [h₃],by linarith only [h₄]⟩⟩,?_⟩
    rintro ⟨⟨hu,hv⟩,_,hy⟩
    rcases h with (h | h) | h <;> linarith only [h,hu,hv,hy]
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h⟩
    refine ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,
      ⟨by linarith only [h₃],by linarith only [h₄]⟩,?_⟩
    by_contra! hn
    obtain ⟨⟨hu,hv⟩,hy⟩ := hn
    exact h ⟨⟨by linarith only [hu],by linarith only [hv]⟩,h₃.le,by linarith only [hy]⟩

end UniqueCFT.Geometry.Pulse
end
