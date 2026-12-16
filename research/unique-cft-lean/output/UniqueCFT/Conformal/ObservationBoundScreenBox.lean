module

public import UniqueCFT.Conformal.ObservationBoundScreen

/-! Pass the finite Ising band estimate to any fixed list of sensors
in the infinite critical state, keeping the same pair of independent
noises throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open Overlap Gibbs Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace Classical

variable {S : Finset Site} {V : Submodule ℝ ProfileSpace}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A T U W : Set (Point 2)} (h : StableMask V T) (k : StableMask V U)
    (m : StableMask V W) {v : ↥S → V} (u : ↥S → V) {w : ↥S → E} (L : V →L[ℝ] E)
    {o : Site} {d R r : ℕ}

/-- At each realization, conditional on the paired noise and spins,
the error is dominated by the band cost in the first masked input. -/
theorem maskError_box_le (hS : S ⊆ box r) (hd : d < R) (he : U = T ∪ A)
    (hv : Signal.Orthogonal v) (hw : Signal.Orthogonal w)
    (hL : ∀ i y, ⟪w i, L y⟫ = ⟪v i, m.select y 0⟫)
    (hi : ∀ i : ↥(box r), d < latticeRadius (i.val - o) →
      ∀ᵐ x ∂volume, x ∈ A → (boxArray (box r) v i).val x = 0)
    (ho : ∀ i : ↥(box r), latticeRadius (i.val - o) < R →
      ∀ᵐ x ∂volume, x ∉ W → (boxArray (box r) v i).val x = 0)
    (z : Pattern S × V × V) :
    |maskError h k v u w L (boxCylinderProbability criticalBeta r S) z| ≤
      bandCost (box r) o d R (field id (boxArray (box r) v) (h.report (Signal.linear u value) z)) := by
  unfold maskError
  rw [density_boxArray v hS, density_boxArray w hS]
  refine abs_log_change_le_bandCost o hd (orthogonal_boxArray _ hv) (orthogonal_boxArray _ hw)
    _ _ _ _ (fun i hi' => h.inner_select_union k he (hi i hi') _ _) ?_ ?_
  · intro i hi'
    rw [inner_boxArray m v w L hL, m.inner_select (ho i hi')]
  · intro i
    rw [inner_boxArray m v w L hL, inner_boxArray m v w L hL]
    apply h.inner_select_change k m he
    rcases lt_or_ge d (latticeRadius (i.val - o)) with hi' | hi'
    · exact Or.inl (hi i hi')
    · exact Or.inr (ho i (hi'.trans_lt hd))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- A uniform finite-volume band estimate suffices for the physical
infinite-volume screening error. At this stage the microscopic mesh is
fixed. The transfer uses continuity only at the actual spin marginal. -/
theorem integral_maskError_le (ν : CriticalState) (hd : d < R) (he : U = T ∪ A)
    (hv : Signal.Orthogonal v) (hw : Signal.Orthogonal w)
    (hL : ∀ i y, ⟪w i, L y⟫ = ⟪v i, m.select y 0⟫)
    (hi : ∀ (D : Finset Site) (i : ↥D), d < latticeRadius (i.val - o) →
      ∀ᵐ x ∂volume, x ∈ A → (boxArray D v i).val x = 0)
    (ho : ∀ (D : Finset Site) (i : ↥D), latticeRadius (i.val - o) < R →
      ∀ᵐ x ∂volume, x ∉ W → (boxArray D v i).val x = 0)
    {B : ℝ} (hB : ∀ᶠ r in atTop,
      (∫ g, bandCost (box r) o d R g
        ∂arrayFieldLaw (boxArray (box r) v) (boxArray (box r) (h.signal u))) ≤ B) :
    let e := fun z : SpinConfiguration × V × V =>
      maskError h k v u w L (mass ν S) (pattern S z.1, z.2)
    let ρ := ν.val.toMeasure.prod ((stdGaussian V).prod (stdGaussian V))
    Integrable e ρ ∧ (∫ z, |e z| ∂ρ) ≤ B := by
  let η := (stdGaussian V).prod (stdGaussian V)
  let F := maskError h k v u w L
  have hm := maskError_measurable h k v u w L
  have hb : Integrable (F (mass ν S)) ((finiteLaw (mass ν S)).prod η) ∧
      (∫ z, |F (mass ν S) z| ∂(finiteLaw (mass ν S)).prod η) ≤ B := by
    apply integrable_limit_of_grid ν S η F hm (maskError_continuousAt h k v u w L ν)
    filter_upwards [hB] with r hr
    intro hS
    have ht := (hm (boxCylinderProbability criticalBeta r S)).comp
      ((measurePreserving_boxPattern hS).prod (MeasurePreserving.id η)).measurable
    obtain ⟨hi', hle⟩ := integral_abs_le_bandCost o hd
      (measurePreserving_boxInput h u hS) ht.aestronglyMeasurable
      (v := boxArray (box r) v) (Eventually.of_forall fun z =>
        maskError_box_le h k m u L hS hd he hv hw hL (hi _) (ho _) (boxPattern hS z.1, z.2))
    exact ⟨hi', hle.trans hr⟩
  have hp := (measurePreserving_pattern ν S).prod (MeasurePreserving.id η)
  rw [← hp.map_eq, integrable_map_measure (hm _).aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable (hm _).abs.aestronglyMeasurable] at hb
  exact hb

end UniqueCFT.Observation.Spin
end
