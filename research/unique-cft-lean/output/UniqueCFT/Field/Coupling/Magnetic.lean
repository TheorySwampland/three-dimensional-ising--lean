module

public import UniqueCFT.Analysis.Coupling.Coordinate
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonzeroQFT.Magnetization

/-!
# A common realization of the critical spins and their field limit

The limit distribution is the first coordinate of the common space.
The other coordinate is a single auxiliary uniform variable. The
original infinite-volume spin law is exact at every selected mesh.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)
open scoped Topology unitInterval

abbrev Space := TemperedField × I

/-- A prescribed field law with one auxiliary randomizer. -/
def law (μ : FieldLaw) : Measure Space := μ.toMeasure.prod volume

instance (μ : FieldLaw) : IsProbabilityMeasure (law μ) := by
  unfold law
  infer_instance

theorem limit_law (μ : FieldLaw) : MeasurePreserving Prod.fst (law μ) μ.toMeasure :=
  measurePreserving_fst

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem normalized_measurable (ν : CriticalState) (p : NormalizationTest)
    {b : ℝ} (hb : 0 < b) : Measurable (normalizedMagnetization ν p b) :=
  (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh hb).2

/-- Coupled convergence for any countable sequence of prescribed tests.
The index extraction does not depend on which test is later evaluated. -/
theorem exists_spin_sample (hμ : IsSubsequentialScalingLimit ν p a μ) (f : ℕ → RealTest) :
    ∃ (s : ℕ → ℕ) (spin : ℕ → Space → SpinConfiguration), StrictMono s ∧
      (∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure) ∧
      ∀ᵐ ω ∂law μ, ∀ i,
        Tendsto (fun n => normalizedMagnetization ν p (a (s n)) (spin n ω) (f i))
          atTop (𝓝 (ω.1 (f i))) := by
  let F := fun (ω : TemperedField) i => ω (f i)
  have hF : Continuous F := continuous_pi fun i => continuous_eval_const (f i)
  let G n := F ∘ normalizedMagnetization ν p (a n)
  have hG n : Measurable (G n) := hF.measurable.comp (normalized_measurable ν p (hμ.1.1 n))
  refine exists_coordinate_sample μ ν.val hF.measurable hG ?_
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hF).congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν.val.map (normalizedMagnetization ν p (a n))).map F).toMeasure =
    (ν.val.map (G n)).toMeasure
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map hF.measurable
      (normalized_measurable ν p (hμ.1.1 n))]

/-- Countable families need not be supplied with an enumeration. -/
theorem exists_spin_family (hμ : IsSubsequentialScalingLimit ν p a μ) {ι : Type*}
    [Countable ι] (f : ι → RealTest) :
    ∃ (s : ℕ → ℕ) (spin : ℕ → Space → SpinConfiguration), StrictMono s ∧
      (∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure) ∧
      ∀ᵐ ω ∂law μ, ∀ i,
        Tendsto (fun n => normalizedMagnetization ν p (a (s n)) (spin n ω) (f i))
          atTop (𝓝 (ω.1 (f i))) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let g := Function.extend e f (fun _ => 0)
  obtain ⟨s, spin, hs, hspin, ht⟩ := exists_spin_sample hμ g
  refine ⟨s, spin, hs, hspin, ?_⟩
  filter_upwards [ht] with ω hω
  intro i
  simpa only [g, he.extend_apply] using hω (e i)

end UniqueCFT.Coupling

end
