module

public import UniqueCFT.Geometry.Pulse.ArmPair
import Mathlib.Tactic.Linarith

/-! One global spacelike slice through the entire sweep of a finite
arm. No differentiability of the bending speed is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Wedge

/-- The union of all moving semicircles, including their tips. -/
def capSurface (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Set Point :=
  {p | ∃ a ∈ Icc 0 L, ∃ u ∈ Icc (-R) R, cap R right a (b a) (c a) u = p}

variable {R L K : ℝ} {b c : ℝ → ℝ}

theorem capSurface_bound (hR : 0 < R) (hL : 0 < L) (hK : 0 ≤ K) (hk : K * R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hb₀ : b 0 = 0) (right : Bool) :
    Slice.Bound (capSurface R L right b c) (capSurface R L right b c) := by
  obtain ⟨K', hK', hle, hk'⟩ := arm_slope_pos hR hK hk
  have hb' (x y : ℝ) : |b x - b y| ≤ K' * |x-y| :=
    (hb x y).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  obtain ⟨C, hC, h⟩ := arm_minkowski hk' (Arm.timeFactor_nonneg hR hL hK' hk')
  refine ⟨C+1, add_pos_of_nonneg_of_pos hC one_pos, ?_⟩
  rintro _ ⟨s, hs, v, hv, rfl⟩ _ ⟨r, hr, u, hu, rfl⟩
  obtain ⟨hz, ht⟩ := Arm.pair hR hL hK' hk' hc hb' hb₀ right hr hs hu hv
  have hn := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_pos.mpr hk').le (sq_nonneg _)).trans hz) (by norm_num : (0 : ℝ) < 6)
  exact (h _ _ hz ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hn)

/-- The reference drift may be shifted by a constant without changing
the spacelike estimate. The zero convention agrees with the disk frame. -/
theorem exists_slice_cap (hR : 0 < R) (hL : 0 < L) (hK : 0 ≤ K) (hk : K * R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (_hc₀ : c 0 = 0) (hb₀ : b 0 = 0) (right : Bool) :
    ∃ f : Slice, ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R,
      cap R right a (b a) (c a) u ∈ f.graph := by
  obtain ⟨f, hf⟩ := (capSurface_bound hR hL hK hk hc hb hb₀ right).slice
  exact ⟨f, fun a ha u hu => hf ⟨a, ha, u, hu, rfl⟩⟩

end UniqueCFT.Geometry.Pulse
end
