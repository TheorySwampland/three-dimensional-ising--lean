module

public import UniqueCFT.Observation.MaskExtension

/-! Joint finite observation space for local patches and the global
experiment. Local profiles are extended by zero in the full spatial
measure. Overlaps between windows are retained in the Gram matrix. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.SpatialFamily

open MeasureTheory

variable {X I J : Type*} {K : J → Type*} [MeasurableSpace X] {μ : Measure X}
    (F : SpatialFamily μ I) (D : J → Set X) (hD : ∀ j, MeasurableSet (D j))
    (G : ∀ j, SpatialFamily (μ.restrict (D j)) (K j))

/-- Enlarge the common span by all local profiles. The local family may
use a different number of coordinates at each patch. -/
def withLocal : SpatialFamily μ (I ⊕ Σ j, K j) where
  profile
    | .inl i => F.profile i
    | .inr ⟨j, k⟩ => (D j).indicator ((G j).profile k)
  mem
    | .inl i => F.mem i
    | .inr ⟨j, k⟩ =>
      (memLp_indicator_iff_restrict (hD j).nullMeasurableSet).mpr ((G j).mem k)

theorem span_le_withLocal : F.span ≤ (F.withLocal D hD G).span := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ((F.withLocal D hD G).vector (.inl i)).property

def globalEmbedding : F.span →ₗᵢ[ℝ] (F.withLocal D hD G).span where
  toLinearMap := Submodule.inclusion (F.span_le_withLocal D hD G)
  norm_map' _ := rfl

theorem globalEmbedding_vector (i : I) :
    F.globalEmbedding D hD G (F.vector i) =
      (F.withLocal D hD G).vector (.inl i) := rfl

theorem extendSignal_vector (j : J) (k : K j) :
    extendSignal μ (hD j) ((G j).vector k).val =
      ((F.withLocal D hD G).vector (.inr ⟨j, k⟩)).val :=
  extendSignal_toLp _ ((G j).mem k)

theorem extendSignal_mem (j : J) :
    ∀ f ∈ (G j).span, extendSignal μ (hD j) f ∈ (F.withLocal D hD G).span := by
  have he : (G j).span ≤ Submodule.comap (extendSignal μ (hD j)).toLinearMap
      (F.withLocal D hD G).span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.mem_comap.mpr
    change extendSignal μ (hD j) ((G j).vector k).val ∈ _
    rw [F.extendSignal_vector D hD G]
    exact Subtype.property _
  exact fun _ hf => he hf

/-- Embed the whole local subspace, including every masked and mirrored
vector, into the joint finite-dimensional space. -/
def localEmbedding (j : J) : (G j).span →ₗᵢ[ℝ] (F.withLocal D hD G).span where
  toLinearMap := ((extendSignal μ (hD j)).toLinearMap.comp (G j).span.subtype).codRestrict
    (F.withLocal D hD G).span (fun x => F.extendSignal_mem D hD G j _ x.property)
  norm_map' x := (extendSignal μ (hD j)).norm_map x.val

theorem localEmbedding_coe (j : J) (f : (G j).span) :
    (F.localEmbedding D hD G j f).val = extendSignal μ (hD j) f.val := rfl

theorem localEmbedding_vector (j : J) (k : K j) :
    F.localEmbedding D hD G j ((G j).vector k) =
      (F.withLocal D hD G).vector (.inr ⟨j, k⟩) :=
  Subtype.ext (F.extendSignal_vector D hD G j k)

theorem localEmbedding_ae (j : J) (f : (G j).span) :
    ⇑(F.localEmbedding D hD G j f).val =ᵐ[μ] (D j).indicator f.val :=
  extendSignal_ae (hD j) f.val

theorem localEmbedding_restrict (j : J) (f : (G j).span) :
    ⇑(F.localEmbedding D hD G j f).val =ᵐ[μ.restrict (D j)] ⇑f.val :=
  extendSignal_restrict (hD j) f.val

/-- Switching local signals before extension and switching their
extensions after embedding are the same operation. -/
theorem localEmbedding_select (j : J) {S : Set X}
    (hl : StableMask (G j).span S) (hg : StableMask (F.withLocal D hD G).span S)
    (f g : (G j).span) :
    F.localEmbedding D hD G j (hl.select f g) =
      hg.select (F.localEmbedding D hD G j f) (F.localEmbedding D hD G j g) :=
  Subtype.ext (extendSignal_switch (hD j) hl.measurable _ _)

end UniqueCFT.Observation.SpatialFamily
end
