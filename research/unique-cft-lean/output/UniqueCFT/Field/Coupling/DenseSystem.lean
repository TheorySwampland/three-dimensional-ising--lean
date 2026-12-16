module

public import UniqueCFT.Field.Coupling.Local

/-! Finite measurements form a generating intersection system for each local field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Cylinder

open Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- A real test with compact support in a prescribed region. -/
abbrev Test (V : Set (Point 2)) :=
  {f : RealTest // HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ V}

variable {V : Set (Point 2)} {ι κ : Type}

/-- The vector of measurements associated to a family of tests. -/
def read (f : ι → Test V) (ω : TemperedField) (i : ι) := ω (f i).val

theorem read_local (f : ι → Test V) : Measurable[localField V] (read f) := by
  let : MeasurableSpace TemperedField := localField V
  exact Measurable.of_eval fun i => measurable_eval (f i).property.1 (f i).property.2

theorem read_measurable (f : ι → Test V) : Measurable (read f) :=
  (read_local f).mono (localField_le V) le_rfl

/-- Events determined by finitely many local tests. -/
def events (V : Set (Point 2)) : Set (Set TemperedField) :=
  {s | ∃ (ι : Type), Finite ι ∧ ∃ (f : ι → Test V) (A : Set (ι → ℝ)),
    MeasurableSet A ∧ s = read f ⁻¹' A}

theorem univ_mem (V : Set (Point 2)) : univ ∈ events V :=
  ⟨Empty, inferInstance, Empty.elim, univ, MeasurableSet.univ, rfl⟩

theorem isPiSystem_events (V : Set (Point 2)) : IsPiSystem (events V) := by
  rintro _ ⟨ι, hi, f, A, ha, rfl⟩ _ ⟨κ, hk, g, B, hb, rfl⟩ _
  let L (x : (ι ⊕ κ) → ℝ) (i : ι) := x (.inl i)
  let R (x : (ι ⊕ κ) → ℝ) (j : κ) := x (.inr j)
  have hL : Measurable L := Measurable.of_eval fun i => measurable_pi_apply _
  have hR : Measurable R := Measurable.of_eval fun j => measurable_pi_apply _
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim f g, L ⁻¹' A ∩ R ⁻¹' B,
    (ha.preimage hL).inter (hb.preimage hR), rfl⟩

theorem generate_events (V : Set (Point 2)) :
    MeasurableSpace.generateFrom (events V) = localField V := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨ι, _, f, A, ha, rfl⟩
    exact (read_local f) ha
  · refine iSup_le fun f => iSup_le fun hf => iSup_le fun hv => ?_
    apply Measurable.comap_le
    intro s hs
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Unit, inferInstance, fun _ => ⟨f, hf, hv⟩, (fun x : Unit → ℝ => x ()) ⁻¹' s,
        (measurable_pi_apply ()) hs, rfl⟩

end UniqueCFT.Coupling.Cylinder

end
