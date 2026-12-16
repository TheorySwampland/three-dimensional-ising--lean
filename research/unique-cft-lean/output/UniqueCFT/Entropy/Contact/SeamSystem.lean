module

public import UniqueCFT.Entropy.Contact.SeamFactor
public import UniqueCFT.Entropy.Planar.System

/-! Record bookkeeping for nested windows. Splitting at a core is a
statement about events modulo the field measure. No literal equality of
completed sigma algebras on different ambient spaces is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α ι : Type*} {m A B C D : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α}

theorem JointEvents.mono (h : JointEvents μ m A B) (ha : A ≤ C) (hb : B ≤ D) :
    JointEvents μ m C D := by
  intro s hs
  obtain ⟨t, ht, he⟩ := h _ hs
  exact ⟨t, sup_le_sup ha hb _ ht, he⟩

namespace System

variable (X : System m μ ι)

/-- Only two types of joint event generation are used, splitting the
whole plane and splitting an exterior into a gap and a farther exterior. -/
structure Split : Prop where
  whole : X.record univ = m
  plane : ∀ i, JointEvents μ m (X.record (X.core i)ᶜ) (X.record (X.core i))
  outside : ∀ i j, X.core j ⊆ X.core i →
    JointEvents μ (X.record (X.core j)ᶜ) (X.record (X.core i)ᶜ)
      (X.record (X.core i \ X.core j))

theorem split (hwhole : X.record univ = m)
    (h : ∀ i U, JointEvents μ (X.record U) (X.record (U \ X.core i)) (X.record (U ∩ X.core i))) :
    X.Split := by
  refine ⟨hwhole, ?_, ?_⟩
  · intro i
    simpa only [hwhole, sdiff_eq, univ_inter] using h i univ
  · intro i j _
    apply (h i (X.core j)ᶜ).mono
    · exact X.mono (fun _ hx => hx.2)
    · exact X.mono (fun _ hx => ⟨hx.2, hx.1⟩)

/-- Nested updates may have different reference windows. -/
theorem nested (h : X.Split) {i j : ι}
    (hc : X.core j ⊆ X.core i) (hw : X.window j ⊆ X.window i) :
    NestedRecords μ m (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.record (X.window j)) (X.record (X.core j)ᶜ)
      (X.record (X.window j \ X.core j)) (X.record (X.window i \ X.core j)) where
  window := X.sub _
  exterior := X.sub _
  inside := X.mono hw
  outer := X.mono (compl_subset_compl.mpr hc)
  gap := X.mono (fun _ hx => hx.2)
  local_gap := X.mono sdiff_subset
  ring := X.mono (sdiff_subset_sdiff Subset.rfl hc)
  small_ring := X.mono (sdiff_subset_sdiff hw Subset.rfl)
  whole := (h.plane j).mono le_rfl (X.mono (X.inside j))
  outside := (h.outside i j hc).mono le_rfl (X.mono (sdiff_subset_sdiff (X.inside i) Subset.rfl))

end System
end UniqueCFT.Entropy.Planar
end
