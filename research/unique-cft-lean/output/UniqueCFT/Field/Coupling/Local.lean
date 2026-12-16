module

public import QFTModel.Ising3D.Definition

/-!
# Local sigma algebras of the magnetic field

Coordinates are evaluations on compactly supported real tests. These
sigma algebras are uncompleted, so their pullbacks and the corresponding
spaces of almost everywhere measurable functions can be formed under any
coupling of the field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- The local information carried by smooth measurements in V. -/
@[instance_reducible]
def localField (V : Set (Point 2)) : MeasurableSpace TemperedField :=
  ⨆ f : RealTest, ⨆ _ : HasCompactSupport (⇑f), ⨆ _ : tsupport (⇑f) ⊆ V,
    MeasurableSpace.comap (fun ω : TemperedField => ω f) inferInstance

variable {U V : Set (Point 2)} {f : RealTest}

theorem measurable_eval (hf : HasCompactSupport (⇑f)) (hV : tsupport (⇑f) ⊆ V) :
    Measurable[localField V] (fun ω : TemperedField => ω f) :=
  Measurable.mono (Measurable.of_comap_le le_rfl)
    (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hV le_rfl))) le_rfl

theorem localField_le (V : Set (Point 2)) :
    localField V ≤ (inferInstance : MeasurableSpace TemperedField) := by
  refine iSup_le fun f => iSup_le fun _ => iSup_le fun _ => ?_
  exact (continuous_eval_const f : Continuous (fun ω : TemperedField => ω f)).measurable.comap_le

theorem localField_mono (h : U ⊆ V) : localField U ≤ localField V := by
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hU => ?_
  exact (measurable_eval hf (hU.trans h)).comap_le

/-- To check measurability into a local field it is enough to check all
of its defining coordinates. -/
theorem measurable_localField {X : Type*} [MeasurableSpace X] {g : X → TemperedField}
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → tsupport (⇑f) ⊆ V →
      Measurable fun x => g x f) : @Measurable X TemperedField _ (localField V) g := by
  apply Measurable.of_comap_le
  simp only [localField, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_le fun f => iSup_le fun hf => iSup_le fun hv => (h f hf hv).comap_le

end UniqueCFT.Coupling

end
