module

public import UniqueCFT.Entropy.Pulse.Variation.Index

/-! Extend each bounded marked segment by constants at its endpoints.
Values on the segment itself and its Lipschitz bound are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse.Layer Set

variable {L x : ℝ} {f : ℝ → ℝ}

def clip (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (max 0 (min L x))

theorem clip_eq (f : ℝ → ℝ) (hx : x ∈ Icc 0 L) : clip L f x = f x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

theorem clip_lip (L : ℝ) (h : Lip f) : Lip (clip L f) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨max 0 C,fun x y => ?_⟩
  have hc : |max 0 (min L x) - max 0 (min L y)| ≤ |x-y| := by
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le (by simp)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  exact (hC _ _).trans (mul_le_mul (le_max_right _ _) hc (abs_nonneg _) (le_max_left _ _))

end UniqueCFT.Entropy.Pulse.Variation
end
