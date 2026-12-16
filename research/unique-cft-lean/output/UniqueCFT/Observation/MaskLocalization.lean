module

public import UniqueCFT.Observation.FiniteDifference.Mask
public import UniqueCFT.Observation.MaskReadout

/-! A switch changes only the inner sites of a model. For each site
either the switch is invisible or the window projection leaves every
reading unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.StableMask

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A S T W : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMask V S) (k : StableMask V T)
    (m : StableMask V W) {v : V}

/-- An arbitrary splice in a region where the sensor vanishes has
zero effect on its linear reading. -/
theorem inner_select_union (he : T = S ∪ A) (hv : ∀ᵐ x ∂μ, x ∈ A → v.val x = 0)
    (y z : V) : ⟪v, k.select y z⟫ = ⟪v, h.select y z⟫ := by
  change ⟪v.val, switchInput T y.val z.val⟫ = ⟪v.val, switchInput S y.val z.val⟫
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, switchInput_apply k.measurable y.val z.val,
    switchInput_apply h.measurable y.val z.val] with x hx ht hs
  by_cases ha : x ∈ A
  · rw [hx ha, inner_zero_left, inner_zero_left]
  by_cases hy : x ∈ S
  · rw [ht.1 (he.symm ▸ Or.inl hy), hs.1 hy]
  · rw [ht.2 (by simp [he, ha, hy]), hs.2 hy]

/-- The projection onto a window preserves the increment whenever a
site is either silent on the changed cell or supported in the window. -/
theorem inner_select_change (he : T = S ∪ A)
    (hv : (∀ᵐ x ∂μ, x ∈ A → v.val x = 0) ∨ (∀ᵐ x ∂μ, x ∉ W → v.val x = 0))
    (y z : V) :
    ⟪v, m.select (k.select y z) 0⟫ - ⟪v, m.select (h.select y z) 0⟫ =
      ⟪v, k.select y z⟫ - ⟪v, h.select y z⟫ := by
  rcases hv with hv | hv
  · have hd : ∀ᵐ x ∂μ, x ∈ A → (m.select v 0).val x = 0 := by
      filter_upwards [hv, switchInput_apply m.measurable v.val (0 : Lp ℝ 2 μ),
        Lp.coeFn_zero ℝ 2 μ] with x hx hm hz
      intro ha
      change switchInput W v.val (0 : Lp ℝ 2 μ) x = _
      by_cases hw : x ∈ W
      · exact (hm.1 hw).trans (hx ha)
      · exact (hm.2 hw).trans hz
    rw [m.inner_parts, m.inner_parts, h.inner_select_union k he hv y z,
      h.inner_select_union k he hd y z, sub_self, sub_self]
  · rw [m.inner_select hv, m.inner_select hv]

end UniqueCFT.Observation.StableMask
end
