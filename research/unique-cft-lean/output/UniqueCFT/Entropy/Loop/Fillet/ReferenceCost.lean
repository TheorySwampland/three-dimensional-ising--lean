module

public import UniqueCFT.Entropy.Loop.Fillet.Segment
public import UniqueCFT.Entropy.Loop.Fillet.Core
import Mathlib.Tactic.Linarith

/-! Subtract exactly the same flat contribution from the entropy of
each endpoint. This subtraction cancels along a concatenation of paths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

def adjusted (S : Finset Site → ℝ) (l q H T d : ℝ) (A : Set ℂ) :=
  cutEntropy S (W l q H) A - block S l q H d (-l) (-T)

variable {S : Finset Site → ℝ} {M : ℝ} {f : ℝ → ℝ → ℝ} {a b l q H R d e T D : ℝ}

theorem Plateau.adjusted_bound (h : Plateau f a b R d e)
    (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hR : 0 < R) (hT : R ≤ T) (hl : T ≤ l)
    (hq : 0 < q) (hD : e ≤ D) (hH : D < H) :
    adjusted S l q H T e (under f b) - adjusted S l q H T d (under f a) -
      core S f a b l q H T ∈ Icc 0 (toll S l q H T R D) := by
  have hu : ∀ x, 0 ≤ f a x ∧ f b x < H :=
    fun x => ⟨(h.bounds x).1,(h.bounds x).2.trans_lt (hD.trans_lt hH)⟩
  have hh := h.columns hs ht hm hq hu l
  rw [h.column_sum hm q H hR hT hl] at hh
  have hr := h.segment_total hs hm he q H hR hT l hD
  unfold adjusted core
  constructor
  · linarith only [hr.1,hh]
  linarith only [hr.2,hh]

theorem triangle_bound {ε x y z A B C E : ℝ}
    (hx : B - A - x ∈ Icc 0 E)
    (hy : C - B - y ∈ Icc 0 E)
    (hz : C - A - z ∈ Icc 0 E) (he : E ≤ ε) :
    |z - x - y| ≤ 2*ε := by
  rw [abs_le]
  constructor
  · linarith only [hx.1,hy.1,hz.1,hz.2,he]
  linarith only [hx.2,hy.2,hz.1,he]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
