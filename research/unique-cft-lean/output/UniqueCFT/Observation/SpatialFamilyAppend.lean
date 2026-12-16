module

public import UniqueCFT.Observation.SpatialFamily

/-! Two spatial families on the same domain can be put in one report
while retaining all cross inner products. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.SpatialFamily

open MeasureTheory

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : SpatialFamily μ I) (G : SpatialFamily μ J)

/-- Concatenate two finite profile lists before taking their span. -/
def append : SpatialFamily μ (I ⊕ J) where
  profile := Sum.elim F.profile G.profile
  mem
    | .inl i => F.mem i
    | .inr j => G.mem j

theorem span_le_left : F.span ≤ (F.append G).span := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ((F.append G).vector (.inl i)).property

theorem span_le_right : G.span ≤ (F.append G).span := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ((F.append G).vector (.inr j)).property

theorem span_append : (F.append G).span = F.span ⊔ G.span := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (F.span_le_left G) (F.span_le_right G))
  rintro _ ⟨i | j, rfl⟩
  · exact (show F.span ≤ F.span ⊔ G.span from le_sup_left) (F.vector i).property
  · exact (show G.span ≤ F.span ⊔ G.span from le_sup_right) (G.vector j).property

end UniqueCFT.Observation.SpatialFamily
end
