module

public import UniqueCFT.Field.MomentDeterminationMesh
import UniqueCFT.Field.ProfileLimit
import IsingI.Moments

/-! A criterion involving only real source evaluations at the lattice cutoff.
The source strengths may depend on the test and accumulate at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

/-- On the full positive mesh, weak convergence entails Laplace convergence
for every compact source, including signed ones. -/
theorem tendsto_fieldLaplace_of_full (hl : IsFullScalingLimit ν p μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun u => fieldLaplace (normalizedFieldLaw ν p u) f)
      (𝓝[>] 0) (𝓝 (fieldLaplace μ f)) := by
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨k, _, _, h⟩ := exists_subsequence_of_tendsto_mesh ν p a ha
  exact ⟨k, tendsto_fieldLaplace (hl.isSubsequentialScalingLimit h.1) hf⟩

/-- Real partition function ratios at arbitrarily small positive strengths,
evaluated for nonnegative compact test functions on the original mesh. -/
def PositiveLaplaceConvergence (ν : CriticalState) (p : NormalizationTest) : Prop :=
  ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
    ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ A : ℝ,
      Tendsto (fun u => fieldLaplace (normalizedFieldLaw ν p u) (t • f)) (𝓝[>] 0) (𝓝 A)

/-- A scalar criterion for the full limit with no reference to a candidate
limiting law or to mixed correlation functions in the hypothesis. -/
theorem PositiveLaplaceConvergence.exists_full (h : PositiveLaplaceConvergence ν p) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  apply exists_full_limit_of_compactness_of_unique ν p
    (IsingI.exists_weakly_convergent_subsequence ν p)
  intro a b μ η hμ hη
  apply law_eq_of_nonneg_compact_laplace_frequently hμ hη
  intro f hf hp
  refine (h f hf hp).mono ?_
  rintro t ⟨A, ht⟩
  have htf : HasCompactSupport (⇑(t • f)) := hf.smul_left (f := fun _ => t)
  have ha : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hμ.1.2, Eventually.of_forall hμ.1.1⟩
  have hb : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hη.1.2, Eventually.of_forall hη.1.1⟩
  exact (tendsto_nhds_unique (tendsto_fieldLaplace hμ htf) (ht.comp ha)).trans
    (tendsto_nhds_unique (ht.comp hb) (tendsto_fieldLaplace hη htf))

theorem positive_laplace_convergence_iff_exists_full (ν : CriticalState) (p : NormalizationTest) :
    PositiveLaplaceConvergence ν p ↔ ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  refine ⟨PositiveLaplaceConvergence.exists_full, ?_⟩
  rintro ⟨μ, hl⟩ f hf _
  exact (Eventually.of_forall fun t => ⟨fieldLaplace μ (t • f),
    tendsto_fieldLaplace_of_full hl (f := t • f) (hf.smul_left (f := fun _ => t))⟩).frequently

end UniqueCFT
end
