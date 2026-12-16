module

public import UniqueCFT.Geometry.Pulse.LayerSingle
import Mathlib.Tactic.Linarith

/-! Restoring a common exterior continuation preserves both the
support and the flat interval of a single upward change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Set

theorem single_of_clipped {L β : ℝ} {u v f g : ℝ → ℝ} (h : Layer.Single L β u v)
    (he : ∀ x, g x - f x = v x - u x) (hf : ∀ x ∈ Icc 0 L, f x = u x) :
    Layer.Single L β f g := by
  have hs : {x | g x ≠ f x} = {x | v x ≠ u x} := by
    ext x
    change g x ≠ f x ↔ v x ≠ u x
    rw [← sub_ne_zero,he,sub_ne_zero]
  obtain ⟨x,hx⟩ := h.changes
  obtain ⟨c,b,d,ha,hb⟩ := h.flat
  refine ⟨fun y => by linarith only [h.mono y,he y],
    fun y => by linarith only [h.height y,he y],
    ⟨x,fun hh => hx (sub_eq_zero.mp ((he x).symm.trans (sub_eq_zero.mpr hh)))⟩,
    c,b,d,by rwa [hs],?_⟩
  intro y hy
  have h₁ := hb hy
  exact ⟨h₁.1,(hf y (Ioo_subset_Icc_self h₁.1)).trans h₁.2⟩

end UniqueCFT.Entropy.Pulse.Variation
end
