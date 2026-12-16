module

public import UniqueCFT.Field.Coupling.Dense
import UniqueCFT.Field.Profile
import IsingI.LawUnique
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Compactly supported measurements generate the entire strong-dual Borel field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- Arbitrary Schwartz evaluations are limits of compactly supported ones. -/
theorem measurable_eval_univ (f : RealTest) :
    Measurable[localField univ] (fun ω : TemperedField => ω f) := by
  let : MeasurableSpace TemperedField := localField univ
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp (SchwartzMap.dense_hasCompactSupport f)
  have hm (n : ℕ) : Measurable (fun ω : TemperedField => ω (g n)) :=
    measurable_eval (hg n) (subset_univ _)
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun ω =>
    (ω.continuous.tendsto f).comp ht)

/-- Hermite coordinates separate fields, and the image of each closed set
is Borel because the strong Schwartz dual is sigma compact. -/
theorem localField_univ :
    localField univ = (inferInstance : MeasurableSpace TemperedField) := by
  apply le_antisymm (localField_le _)
  have hc : Measurable[localField univ] fieldCoordinate := by
    let : MeasurableSpace TemperedField := localField univ
    exact Measurable.of_eval fun _ => measurable_eval_univ _
  change borel TemperedField ≤ _
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le ?_
  intro A hA
  have hs : IsSigmaCompact A :=
    IsingI.temperedField_sigmaCompactSpace.isSigmaCompact_univ.of_isClosed_subset hA (subset_univ _)
  have hm : MeasurableSet (fieldCoordinate '' A) := by
    obtain ⟨K, hK, hcov⟩ := hs.image continuous_fieldCoordinate
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  simpa only [injective_fieldCoordinate.preimage_image] using hc hm

/-- Dense finite cylinders in the full L² space of a field law. -/
theorem exists_cylinder_univ {μ : FieldLaw} (b : Lp ℝ 2 μ.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ) (C : ℝ),
      (∀ i, HasCompactSupport (⇑(f i))) ∧ Continuous G ∧ (∀ y, |G y| ≤ C) ∧
      ∃ v : Lp ℝ 2 μ.toMeasure,
        v =ᵐ[μ.toMeasure] (fun ω => G (fun i => ω (f i))) ∧ dist b v ≤ ε := by
  have hb : b ∈ lpMeas ℝ ℝ (localField univ) 2 μ.toMeasure := by
    rw [localField_univ]
    exact mem_lpMeas_self μ.toMeasure b
  obtain ⟨n, f, G, C, hf, hG, hC, hv⟩ := exists_cylinder univ hb hε
  exact ⟨n, f, G, C, fun i => (hf i).1, hG, hC, hv⟩

end UniqueCFT.Coupling

end
