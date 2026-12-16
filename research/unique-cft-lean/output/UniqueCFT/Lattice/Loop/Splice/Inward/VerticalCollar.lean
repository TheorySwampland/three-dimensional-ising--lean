module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalInset
import Mathlib.Tactic.Linarith

/-! The half-width core is an intermediate collar between the original
windows and the boundary of the new opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

variable {p : Track} {B U V : Set ℂ} {q : ℝ}

theorem core_inside (p : Track) (hq : 0 < q) :
    closure (core p (q/2)) ⊆ room p q := by
  intro z hz
  obtain ⟨hx,hy⟩ := weak_core hz
  left
  refine ⟨by linarith only [hx,hq],?_⟩
  rcases le_max_iff.mp hy with hy|hy
  · exact lt_max_of_lt_left (by linarith only [hy,hq])
  exact lt_max_of_lt_right (by linarith only [hy,hq])

theorem core_center (p : Track) (hq : 0 < q) : p.midpoint ∈ core p q := by
  simp only [core,midpoint,pole,mem_ofPred_eq,abs_zero,neg_add_cancel]
  exact ⟨by linarith only [p.size,hq],lt_max_of_lt_left (by linarith only [p.size,hq])⟩

theorem whole_core (h : Vertical p B U V) (hl : p.ρ/4096 ≤ q) :
    closure (U ∪ B ∪ V) ⊆ core p (q/2) := by
  intro z hz
  have hx := (Complex.abs_re_le_norm z).trans (h.bound z hz)
  refine ⟨by linarith only [hx,hl,p.size],?_⟩
  by_cases hs : |z.re| ≤ p.ρ/4
  · apply lt_max_of_lt_left
    have h₁ : z.im ≤ p.ρ/16384 := h.narrow_depth hz hs false
    have h₂ : -p.ρ-z.im ≤ p.ρ/16384 := h.narrow_depth hz hs true
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,hl,p.size]
  apply lt_max_of_lt_right
  have hy := (Complex.abs_im_le_norm z).trans (h.bound z hz)
  rw [abs_lt]
  constructor <;> linarith only [(abs_le.mp hy).1,(abs_le.mp hy).2,lt_of_not_ge hs,hl,p.size]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
