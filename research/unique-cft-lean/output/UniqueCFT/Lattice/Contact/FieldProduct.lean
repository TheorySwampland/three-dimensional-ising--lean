module

public import UniqueCFT.Lattice.Contact.Noise
public import UniqueCFT.Lattice.ExternalField.Family
public import UniqueCFT.Lattice.Observation.CellGibbs

/-! Transfer positive spin product bounds to tests of one noisy field.
Disjointness is required of the model tests. The input supports need only
obey the stated spin product bound, and the input array is arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Overlap Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid IsingI.Harnack
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D U : Finset Site} {v : ↥D → E} {u : ↥U → E}

/-- Support of a test of the field, before composing with the report. -/
def FieldLocal (S : Finset ↥D) (F : (↥D → ℝ) → ℝ) : Prop :=
  ∀ g h, (∀ x ∈ S, g x = h x) → F g = F h

variable {S : Finset ↥D} {T : Finset ↥U} {F : (↥D → ℝ) → ℝ}

theorem FieldLocal.noiseLocal (h : FieldLocal S F) (v : ↥D → E) (y : E) :
    NoiseLocal v S (fun z => F (field id v (y + z))) := by
  intro z z' he
  apply h
  intro x hx
  rw [field_id, field_id, inner_add_right, inner_add_right, he x hx]

theorem FieldLocal.spinLocal (h : FieldLocal S F)
    (hvis : ∀ x ∈ S, ∀ y ∉ T, ⟪v x, u y⟫ = 0) (z : E) :
    SpinLocal T (fun σ => F (field id v (inputSignal u σ + z))) := by
  intro σ τ he
  apply h
  intro x hx
  rw [field_id, field_id, inner_add_right, inner_add_right]
  congr 1
  simp only [inputSignal, Signal.linear, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ T
  · rw [spin, spin, id_eq, he y hy]
  · rw [hvis x hx y hy, mul_zero, mul_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Average over fresh Gaussian noise while keeping every input spin fixed. -/
def conditionalTest (v : ↥D → E) (u : ↥U → E) (F : (↥D → ℝ) → ℝ) (σ : ↥U → Bool) : ℝ :=
  ∫ z, F (field id v (inputSignal u σ + z)) ∂stdGaussian E

omit [BorelSpace E] in
theorem FieldLocal.conditionalTest (h : FieldLocal S F)
    (hvis : ∀ x ∈ S, ∀ y ∉ T, ⟪v x, u y⟫ = 0) :
    SpinLocal T (conditionalTest v u F) := by
  intro σ τ he
  exact integral_congr_ae (.of_forall fun z => h.spinLocal hvis z σ τ he)

theorem integral_arrayFieldLaw (hF : Integrable F (arrayFieldLaw v u)) :
    (∫ g, F g ∂arrayFieldLaw v u) =
      DSS.average (coupling (graph U)) 0 (conditionalTest v u F) := by
  have hm : MeasurePreserving (field id v) (inputLaw u) (arrayFieldLaw v u) :=
    ⟨Measurable.of_eval (measurable_field_id v), rfl⟩
  have hn := hm.comp (report_preserving u)
  have hi := (hn.integrable_comp hF.aestronglyMeasurable).mpr hF
  rw [← hn.map_eq, integral_map hn.measurable.aemeasurable
    (by rw [hn.map_eq]; exact hF.aestronglyMeasurable)]
  change Integrable _ ((gibbsLaw (coupling (graph U)) 0).prod (stdGaussian E)) at hi
  exact (integral_prod _ hi).trans (integral_gibbsLaw _ _ _)

variable {ι : Type*} {I : Finset ι} {P : ι → Finset ↥D} {Q : ι → Finset ↥U}
    {G : ι → (↥D → ℝ) → ℝ}

theorem conditionalTest_prod (hv : Signal.Orthogonal v)
    (hd : (I : Set ι).Pairwise fun i j => Disjoint (P i) (P j))
    (mf : ∀ i ∈ I, Measurable (G i)) (hl : ∀ i ∈ I, FieldLocal (P i) (G i))
    (u : ↥U → E) (σ : ↥U → Bool) :
    conditionalTest v u (fun g => ∏ i ∈ I, G i g) σ =
      ∏ i ∈ I, conditionalTest v u (G i) σ := by
  have hm : Measurable (field id v) := Measurable.of_eval (measurable_field_id v)
  exact integral_prod_noiseLocal hv hd
    (fun i hi => (mf i hi).comp (hm.comp (measurable_const.add measurable_id)))
    (fun i hi => (hl i hi).noiseLocal v (inputSignal u σ))

/-- The only possible multiplicative loss comes from the spin law. -/
theorem integral_prod_arrayFieldLaw_le {C : ℝ} (hv : Signal.Orthogonal v)
    (hd : (I : Set ι).Pairwise fun i j => Disjoint (P i) (P j))
    (hvis : ∀ i ∈ I, ∀ x ∈ P i, ∀ y ∉ Q i, ⟪v x, u y⟫ = 0)
    (hprod : SpinProductBound (coupling (graph U)) 0 I Q C)
    (mf : ∀ i ∈ I, Measurable (G i)) (hl : ∀ i ∈ I, FieldLocal (P i) (G i))
    (hp : ∀ i ∈ I, ∀ g, 0 ≤ G i g)
    (hi : ∀ i ∈ I, Integrable (G i) (arrayFieldLaw v u))
    (hi' : Integrable (fun g => ∏ i ∈ I, G i g) (arrayFieldLaw v u)) :
    (∫ g, ∏ i ∈ I, G i g ∂arrayFieldLaw v u) ≤
      C ^ I.card * ∏ i ∈ I, ∫ g, G i g ∂arrayFieldLaw v u := by
  rw [integral_arrayFieldLaw hi']
  rw [funext (conditionalTest_prod hv hd mf hl u)]
  have he := hprod (fun i => conditionalTest v u (G i))
    (fun i h => (hl i h).conditionalTest (hvis i h))
    (fun i h _ => integral_nonneg fun _ => hp i h _)
  exact he.trans_eq (congrArg (C ^ I.card * ·)
    (Finset.prod_congr rfl fun i h => (integral_arrayFieldLaw (hi i h)).symm))

end UniqueCFT.Observation.Gibbs
end
