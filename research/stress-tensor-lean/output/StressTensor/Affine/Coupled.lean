module

public import StressTensor.Affine.Relay
public import StressTensor.Affine.Locality.Coupling.Law

/-! The two physical couplings used to localize an increment. For a
change of mask the signal is held fixed. For a crop the mask is held
fixed and the discarded model coordinates have zero strength. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound finiteLaw finiteLaw_probability)
open Locality.Coupling (Triple common experiment pull)
open Amplified (mask_apply)

variable {D : Finset Site} {P B T U : Finset ↥D} {a b c : Site → ℝ}
    {ν : CriticalState} {u : Site → Point 2} {γ : Site → ℝ} {K : ℝ}

def suppliedScore (ν : CriticalState) (a b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ) (B T : Finset ↥D) (z : Triple D) :=
  score ν D b u γ (supplied a b B T z)

def spinScore (ν : CriticalState) (b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ) (T : Finset ↥D) (z : SpinConfiguration × Ward.Noise D) :=
  score ν D b u γ (report D b T z.1 z.2)

/-- Locality in the larger experiment implies locality on the original
pair of channels, prior to taking any conditional spin expectation. -/
theorem relay_bound (hb : Active a b B P T) (hc : Active a c B P U)
    (h : L2Bound (experiment ν a B)
      (fun z => suppliedScore ν a c u γ B U z - suppliedScore ν a b u γ B T z) K) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D))
      (fun z => spinScore ν c u γ U z - spinScore ν b u γ T z) K := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  let f (z : Sample D) :=
    sampleScore ν D c u γ U z.1 z.2 - sampleScore ν D b u γ T z.1 z.2
  have hm : Measurable f :=
    (sampleScore_measurable ν c u γ U).sub (sampleScore_measurable ν b u γ T)
  have hp := (MeasurePreserving.id (finiteLaw (prior ν D))).prod (relay_preserving B P)
  have hi : L2Bound (law ν D) f K := by
    refine L2Bound.of_comp ?_ hp hm.aemeasurable
    refine (pull ν a B h).congr (.of_forall fun z => ?_)
    exact congrArg₂ (· - ·) (hc.score ν u γ z.1 z.2) (hb.score ν u γ z.1 z.2)
  have he := (pattern_preserving ν D).prod (MeasurePreserving.id (Ward.noise D))
  refine (hi.comp he).congr (.of_forall fun z => ?_)
  change sampleScore ν D c u γ U (UniqueCFT.Entropy.readPattern (stencil D) z.1) z.2 -
    sampleScore ν D b u γ T (UniqueCFT.Entropy.readPattern (stencil D) z.1) z.2 = _
  simp only [sampleScore,signal_read,spinScore,report]

theorem active_mask (hb : ∀ i ∈ D, 0 ≤ b i)
    (he : ∀ i ∈ B, i ∈ T ↔ i ∈ U) : Active (common b b T U) b B (T ∪ U) T := by
  refine ⟨Finset.subset_union_left,?_,?_⟩
  · intro i hi hu
    exact (Finset.mem_union.mp hu).elim id (he i hi).mpr
  intro i _
  have hn := hb _ i.property
  by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;>
    simp [common,ht,hu,max_eq_left hn,max_eq_right hn]

theorem relay_mask (hb : ∀ i ∈ D, 0 ≤ b i) (he : ∀ i ∈ B, i ∈ T ↔ i ∈ U)
    (h : L2Bound (experiment ν (common b b T U) B)
      (fun z => suppliedScore ν (common b b T U) b u γ B U z -
        suppliedScore ν (common b b T U) b u γ B T z) K) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D))
      (fun z => spinScore ν b u γ U z - spinScore ν b u γ T z) K := by
  have hu := active_mask (T := U) (U := T) hb (fun i hi => (he i hi).symm)
  rw [Finset.union_comm U, Locality.Coupling.common_swap b b U T] at hu
  exact relay_bound (active_mask hb he) hu h

theorem active_crop (hb : ∀ i ∈ D, 0 ≤ b i) (he : ∀ i ∈ D, c i = b i ∨ c i = 0) :
    Active (common b c T T) b B T T ∧ Active (common b c T T) c B T T := by
  have h (i : ↥D) : common b c T T i = if i ∈ T then b i else 0 := by
    have hu := hb _ i.property
    rcases he _ i.property with e | e <;> by_cases ht : i ∈ T <;>
      simp [common,ht,e,max_eq_left hu]
  refine ⟨⟨Finset.Subset.refl _,fun _ _ => id,fun i _ => h i⟩,
    ⟨Finset.Subset.refl _,fun _ _ => id,?_⟩⟩
  intro i hi
  rw [h i,(he _ i.property).resolve_right hi]

theorem relay_crop (hb : ∀ i ∈ D, 0 ≤ b i) (he : ∀ i ∈ D, c i = b i ∨ c i = 0)
    (h : L2Bound (experiment ν (common b c T T) B)
      (fun z => suppliedScore ν (common b c T T) c u γ B T z -
        suppliedScore ν (common b c T T) b u γ B T z) K) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D))
      (fun z => spinScore ν c u γ T z - spinScore ν b u γ T z) K :=
  relay_bound (active_crop hb he).1 (active_crop hb he).2 h

end StressTensor.Affine
end
