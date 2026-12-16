module

public import UniqueCFT.Field.Profile
import NonzeroQFT.Hermite
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Determination of the field law by its real smeared marginals.
A joint linear functional is evaluation at a single linear combination of tests.
Finite-dimensional uniqueness and the Hermite coordinates then determine the Borel law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D

variable {μ η : FieldLaw}

/-- Every linear combination of finitely many smearings is itself one smearing. -/
theorem exists_test_of_linear_projection {ι : Type*} [Fintype ι] (f : ι → RealTest)
    (L : StrongDual ℝ (ι → ℝ)) :
    ∃ g : RealTest, ∀ ω : TemperedField, L (fun i => ω (f i)) = ω g := by
  classical
  let A (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  refine ⟨∑ i, A i 1 • f i, fun ω => ?_⟩
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change A i (ω (f i)) = ω (A i 1 • f i)
  rw [map_smul, smul_eq_mul, mul_comm]
  simpa only [smul_eq_mul, mul_one] using (A i).map_smul (ω (f i)) 1

/-- Equality of all single marginals implies equality of every finite joint law. -/
theorem joint_eq_of_marginals
    (h : ∀ f : RealTest, μ.toMeasure.map (fun ω => ω f) = η.toMeasure.map (fun ω => ω f))
    {ι : Type*} [Fintype ι] (f : ι → RealTest) :
    μ.toMeasure.map (fun ω i => ω (f i)) = η.toMeasure.map (fun ω i => ω (f i)) := by
  have hf : Continuous (fun (ω : TemperedField) i => ω (f i)) :=
    continuous_pi fun i => continuous_eval_const (f i)
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨g, hg⟩ := exists_test_of_linear_projection f L
  have he : L ∘ (fun (ω : TemperedField) i => ω (f i)) = (fun ω : TemperedField => ω g) :=
    funext hg
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hf.measurable,
    Measure.map_map L.continuous.measurable hf.measurable, he, h g]

/-- The real one-dimensional marginals determine the full field law. -/
theorem field_law_ext_of_marginals
    (h : ∀ f : RealTest, μ.toMeasure.map (fun ω => ω f) = η.toMeasure.map (fun ω => ω f)) :
    μ = η := by
  apply law_ext_of_coordinates
  let P (J : Finset ℕ) := μ.toMeasure.map (fun ω i => fieldCoordinate ω (i : J))
  have hproj (ρ : FieldLaw) (J : Finset ℕ) :
      (ρ.toMeasure.map fieldCoordinate).map (J.restrict (π := fun _ => ℝ)) =
        ρ.toMeasure.map (fun ω i => fieldCoordinate ω (i : J)) :=
    Measure.map_map (Finset.measurable_restrict _) continuous_fieldCoordinate.measurable
  refine IsProjectiveLimit.unique (α := fun _ : ℕ => ℝ) (P := P) (hproj μ) ?_
  intro J
  rw [hproj]
  exact (joint_eq_of_marginals h
    (fun i : J => ConstructiveQFT.Model.Ising3D.ScalingLimit.hermiteBasis i)).symm

/-- Joint laws of all finite tuples of Schwartz tests determine the field law. -/
theorem field_law_ext_of_joint
    (h : ∀ (n : ℕ) (f : Fin n → RealTest),
      μ.toMeasure.map (fun ω i => ω (f i)) = η.toMeasure.map (fun ω i => ω (f i))) :
    μ = η := by
  apply field_law_ext_of_marginals
  intro f
  have hf : Measurable (fun (ω : TemperedField) (_ : Fin 1) => ω f) :=
    (continuous_pi fun _ => continuous_eval_const f).measurable
  have he := congrArg (Measure.map (fun y : Fin 1 → ℝ => y 0)) (h 1 (fun _ => f))
  rw [Measure.map_map (measurable_pi_apply 0) hf, Measure.map_map (measurable_pi_apply 0) hf] at he
  exact he

end UniqueCFT
end
