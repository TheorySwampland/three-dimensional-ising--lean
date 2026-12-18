module

public import StressTensor.Affine.Locality.Coupling.Law

/-!
Conditional on an actual spin pattern, each coupled input has its own
masked Gaussian law.  Their difference can therefore be averaged on
each spin fiber by Jensen, keeping the same root mean square bound.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)
open StressTensor.Affine.Amplified (mask mask_apply)

variable {D : Finset Site} {a b c : Site → ℝ} {T T' : Finset ↥D}
    (ν : CriticalState) (B : Finset ↥D) (u : Site → Point 2)

theorem gaussian (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i) :
    MeasurePreserving (fun w : Triple D => select B w.2 (lower a b T w.1))
      (noise D) (stdGaussian (Space D)) := by
  have hs : MeasurePreserving Prod.swap ((stdGaussian (Space D)).prod (stdGaussian (Space D)))
      ((stdGaussian (Space D)).prod (stdGaussian (Space D))) := Measure.measurePreserving_swap
  exact (select_preserving B).comp (hs.comp
    ((lower_gaussian hb ha).prod (MeasurePreserving.id (stdGaussian (Space D)))))

theorem combine (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i)
    (hB : ∀ i ∈ B, a i = mask T b i) (σ : State D) (w : Triple D) :
    select B (joint a B σ w).2 (lower a b T (joint a B σ w).1) =
      select B w.2 (lower a b T w.1) + select T (signal D b σ) 0 := by
  simp only [joint,outer_lower B hb ha,Norm.innerSignal,select_add]
  rw [add_comm]
  congr 1
  ext i
  by_cases hi : i ∈ B
  · by_cases ht : i ∈ T <;>
      simp [hi,ht,signal,UniqueCFT.Transfer.record,rawSignal,hB i hi]
  simp [hi]

theorem single (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i)
    (hB : ∀ i ∈ B, a i = mask T b i) (σ : State D) :
    let F := fun w => score ν D b u 0
      (select B (joint a B σ w).2 (lower a b T (joint a B σ w).1))
    Integrable F (noise D) ∧
      (∫ w, F w ∂noise D) = ∫ w, sampleScore ν D b u 0 T σ w ∂Ward.noise D := by
  have hp := gaussian B hb ha
  have hm := (score_continuous ν D b u 0).measurable
  simp only [combine B hb ha hB]
  constructor
  · exact ((score_shift ν D b u 0 (select T (signal D b σ) 0)).comp_measurePreserving hp).integrable
      (by norm_num)
  have hi : Measurable (fun y => score ν D b u 0 (y + select T (signal D b σ) 0)) :=
    hm.comp (measurable_id.add measurable_const)
  rw [show (∫ w, sampleScore ν D b u 0 T σ w ∂Ward.noise D) =
      ∫ y, score ν D b u 0 (y + select T (signal D b σ) 0) ∂stdGaussian (Space D) from
      integral_masked T _ _ hm,← hp.map_eq,integral_map hp.measurable.aemeasurable hi.aestronglyMeasurable]

theorem mean {K : ℝ} (hb : ∀ i ∈ D, 0 ≤ b i) (hc : ∀ i ∈ D, 0 ≤ c i)
    (hbc : ∀ i ∈ B, b i = c i) (ht : ∀ i ∈ B, i ∈ T ↔ i ∈ T')
    (h : L2Bound (experiment ν (common b c T T') B) (fun z =>
      score ν D c u 0 (select B z.2 (lower (common b c T T') c T' z.1)) -
      score ν D b u 0 (select B z.2 (lower (common b c T T') b T z.1))) K) :
    L2Bound ν.val.toMeasure (meanScore ν D c u 0 T' - meanScore ν D b u 0 T) K := by
  let a := common b c T T'
  have hb' (i : ↥D) : mask T b i ≤ a i := le_max_left _ _
  have hc' (i : ↥D) : mask T' c i ≤ a i := le_max_right _ _
  have he (i : ↥D) (hi : i ∈ B) : mask T b i = mask T' c i := by
    simp only [mask_apply,hbc i hi,ht i hi]
  have h₁ (i : ↥D) (hi : i ∈ B) : a i = mask T b i := by
    change max (mask T b i) (mask T' c i) = _
    rw [he i hi,max_self]
  have h₂ (i : ↥D) (hi : i ∈ B) : a i = mask T' c i := (h₁ i hi).trans (he i hi)
  refine meanScore_sub_cost (pull ν a B h) ?_
  intro σ
  obtain ⟨hi,he⟩ := single ν B u hc hc' h₂ σ
  obtain ⟨hi',he'⟩ := single ν B u hb hb' h₁ σ
  rw [integral_sub hi hi',he,he',
    integral_sub (sampleScore_integrable _ _ _ _ _ _ _) (sampleScore_integrable _ _ _ _ _ _ _)]

end StressTensor.Affine.Locality.Coupling
