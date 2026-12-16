module

public import UniqueCFT.Entropy.Loop.Fillet.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The end strip has fixed length b. On every other part of the
platform the pressure has the small half-disk bound, uniformly in
the location of the two distant edges of the rectangle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory TwoSided

variable {S : Finset Site → ℝ} {M l q h D T R b δ : ℝ}

theorem margin_bound (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hD : 0 < D) (hR : 0 < R) (_hb : 0 < b)
    (hp : pressure S (Step.halfDisk b) 0 ≤ δ)
    (ht : b+R ≤ T) (hl : T+b ≤ l) (hq : 0 ≤ q) (hh : D+b ≤ h) :
    |block S l q h D (-T) (-T+R)| ≤ δ*R*D := by
  have hu := block_bound (S := S) (l := l) (q := q) (h := h) hD.le
    (le_add_of_nonneg_right (a := -T) hR.le) (δ := δ) (by
      intro y hy x hx
      exact (P_interior hs hm he (by linarith only [hl,hx.1])
        (by linarith only [ht,hx.2]) hq hy.1.le
        (by linarith only [hy.2,hh])).trans hp)
  rwa [add_sub_cancel_left] at hu

theorem total_bound (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hD : 0 < D) (hR : 0 < R) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hp : pressure S (Step.halfDisk b) 0 ≤ δ)
    (ht : b+R ≤ T) (hl : T+b ≤ l) (hq : 0 ≤ q) (hh : D+b ≤ h) :
    |total S l q h D T R| ≤ M*b*D + (δ*D)*l := by
  have h₁ : -l ≤ -l+b := le_add_of_nonneg_right hb.le
  have h₂ : -l+b ≤ -T+R := by linarith only [hl,hR]
  have h₃ := block_bound (S := S) (l := l) (q := q) (h := h) hD.le h₁
    (fun _ _ _ _ => P_bound hm _ _ _ _ _)
  rw [add_sub_cancel_left] at h₃
  have h₄ := block_bound (S := S) (l := l) (q := q) (h := h) hD.le h₂ (δ := δ)
    (fun _ hy _ hx => (P_interior hs hm he hx.1.le (by linarith only [hx.2,ht]) hq hy.1.le
      (by linarith only [hy.2,hh])).trans hp)
  rw [total,← block_append hm h₁ h₂]
  refine (abs_add_le _ _).trans (add_le_add h₃ (h₄.trans ?_))
  rw [mul_right_comm δ]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht,hb]) (mul_nonneg hδ hD.le)

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
