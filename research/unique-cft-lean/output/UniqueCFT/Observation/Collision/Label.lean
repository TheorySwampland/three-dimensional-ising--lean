module

public import UniqueCFT.Observation.Collision.Slice

/-!
# Splitting off the removed labels

An arbitrary choice of removed labels is expressed as an equivalence
from a disjoint sum. Reordering the labels and placing the exterior
record next to the unremoved positions preserves the product measure.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory

variable {B X : Type*} [MeasurableSpace B] [MeasurableSpace X] {r m n : ℕ}

/-- Place the removed and remaining coordinates back in the original order. -/
def assemble (e : Fin r ⊕ Fin m ≃ Fin n) (y : Fin r → X) (x : Fin m → X) : Fin n → X :=
  MeasurableEquiv.piCongrLeft (fun _ => X) e
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => X)).symm (y, x))

@[simp] theorem assemble_left (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i : Fin r) :
    assemble e y x (e (.inl i)) = y i := by
  simp [assemble, MeasurableEquiv.coe_piCongrLeft]
  rfl

@[simp] theorem assemble_right (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i : Fin m) :
    assemble e y x (e (.inr i)) = x i := by
  simp [assemble, MeasurableEquiv.coe_piCongrLeft]
  rfl

/-- Product of one common measure over a list of labels. -/
abbrev locations (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

/-- Change of variables for applying the conditional estimate at fixed
values of the removed coordinates. -/
theorem measurePreserving_assemble (ρ : Measure B) (μ : Measure X)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] (e : Fin r ⊕ Fin m ≃ Fin n) :
    MeasurePreserving
      (fun z : (Fin r → X) × B × (Fin m → X) => (z.2.1, assemble e z.1 z.2.2))
      ((locations μ r).prod (ρ.prod (locations μ m))) (ρ.prod (locations μ n)) := by
  have hr := measurePreserving_piCongrLeft (fun _ : Fin n => μ) e
  have hsplit := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin r ⊕ Fin m => μ)
  have ha := (measurePreserving_prodAssoc (locations μ r) ρ (locations μ m)).symm
  have hb := (Measure.measurePreserving_swap (μ := locations μ r) (ν := ρ)).prod
    (MeasurePreserving.id (locations μ m))
  have hc := measurePreserving_prodAssoc ρ (locations μ r) (locations μ m)
  exact ((MeasurePreserving.id ρ).prod (hr.comp hsplit)).comp (hc.comp (hb.comp ha))

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ}
    {ξ : Ω → X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    {γ c K a : ℝ} {w : Fin m → ℝ}

/-- Conditional box estimate on the original product space, with any
ordering of the labels. -/
theorem bound_of_labels (e : Fin r ⊕ Fin m ≃ Fin n)
    {F : B × (Fin n → X) → ℝ} {S : Set (Fin r → X)} {V : ℝ}
    (mp : ∀ s, Measurable (fun b => p b s)) (hp : ∀ b s, 0 ≤ p b s)
    (hp1 : ∀ b, ∑ s, p b s = 1) (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hw : ∀ i, 0 < w i) (hV : 0 ≤ V) (hS : MeasurableSet S)
    (hvol : (locations μ r).real S ≤ V ^ 2)
    (hF : MemLp F 2 (ρ.prod (locations μ n)))
    (hz : ∀ y ∉ S, ∀ z : B × (Fin m → X), F (z.1, assemble e y z.2) = 0)
    (hs : ∀ y ∈ S, Slice ρ p ξ μ γ c K a w (fun z => F (z.1, assemble e y z.2))) :
    lpNorm F 2 (ρ.prod (locations μ n)) ≤
      V * (labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
        a * ∏ i, w i ^ kappa γ) := by
  have hm := measurePreserving_assemble ρ μ e
  rw [← toReal_eLpNorm, ← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hm,
    toReal_eLpNorm]
  exact bound_of_slices mp hp hp1 ha hc hK hw hV hS hvol
    (hF.comp_measurePreserving hm) hz hs

end UniqueCFT.Observation.Collision
end
