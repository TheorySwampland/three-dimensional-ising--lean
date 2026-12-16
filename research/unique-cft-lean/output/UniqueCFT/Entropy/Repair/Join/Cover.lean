module

public import UniqueCFT.Entropy.Repair.Join.Grid
public import UniqueCFT.Entropy.Repair.Join.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unweighted interior of a half-arc is covered by the sum
of normal errors and the actual reference pressure measurements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Sweep Set MeasureTheory Real

variable {S : Finset Site → ℝ} {M N R r a β c : ℝ} {G : CapGraph}
    (h : Half)

def fee (S : Finset Site → ℝ) (N R r a β c : ℝ) (i : ℕ) :=
  4*c * referenceCost S N |h.signed R r| (h.other R r) β +
    (h.link (h.mark c i)).cost S N R r a β

theorem fee_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 < β) (ht : β < π) (hc : 1 ≤ c) (i : ℕ) : 0 ≤ h.fee S N R r a β c i :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hc))
    (referenceCost_nonneg hs he hn (h.positive hR hr).1 (h.positive hR hr).2 hb ht))
    (Link.cost_nonneg _ _ _ (add_pos hR hr).le ha _)

theorem cover (hw : h.Sized) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hp : Patch G (N*R) (N*r) a) (hb : 0 < β) (ht : β < π)
    (hl : β ≤ a) (hc : 1 ≤ c) (ha : a ≤ 4*c*β) :
    a * ((R+r) * (field hs.site G N).halfMass
      (h.vertex R r a) (h.start a) (h.signed R r) h.dir β (h.length a)) ≤
        ∑ i ∈ Finset.range (count c), h.fee S N R r a β c i := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := h.cut c a β) (n := count c)
    (fun _ _ => (field hs.site G N).integrable_drop
      (h.vertex R r a) (h.start a) (h.signed R r) h.dir _ _)
  rw [h.start_cut hw hp.tiny hl,h.end_cut hw hp.tiny hb hc] at hi
  rw [halfMass,← hi,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases h.cut_cases hp.tiny.pos hb hc ha i with h₀|⟨x,y,hx,hy,hxy,h₁,h₂⟩
  · rw [h₀,intervalIntegral.integral_same,mul_zero,mul_zero]
    exact h.fee_nonneg hs he hn hR hr hp.tiny.pos.le hb ht hc i
  rw [h₁,h₂]
  exact h.payment (h.mark c i) hs hf he hn hR hr hp hb ht ha hx hy hxy

end UniqueCFT.Entropy.Repair.Join.Half
end
