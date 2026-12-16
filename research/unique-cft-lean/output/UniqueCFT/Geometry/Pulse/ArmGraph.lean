module

public import UniqueCFT.Geometry.Pulse.ArmCausal
public import UniqueCFT.Geometry.Pulse.ArmSlice

/-! Each open subluminal arm admits one global spacelike Cauchy
graph containing the moving semicircles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

theorem exists_slice_arm {R L K : ℝ} {b c : ℝ → ℝ} (hR : 0 < R) (hL : 0 < L)
    (hK : 0 ≤ K) (hk : K * R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) (right : Bool) :
    ∃ f : Slice, ∀ x ∈ arm R L right b c, ∀ y ∈ f.graph, ¬spacelike x y → y ∈ arm R L right b c := by
  obtain ⟨f,hf⟩ := exists_slice_cap hR hL hK hk hc hb hc₀ hb₀ right
  have hbl : LipschitzWith ⟨K,hK⟩ b :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by simp only [Real.dist_eq]; exact hb x y
  exact ⟨f, arm_causal hf hL hR (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)
    hbl.continuous hc₀ hb₀⟩

end UniqueCFT.Geometry.Pulse
end
