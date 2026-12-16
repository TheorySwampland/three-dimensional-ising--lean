module

public import UniqueCFT.Lattice.Transfer.Family
public import UniqueCFT.Lattice.Mixing.GermMoment
public import UniqueCFT.Entropy.Kosaki.GermWitness

/-!
# Spin record subspaces on a common realization of the lattice laws
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Entropy Entropy.Kosaki Mixing QFTModel.Ising3D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : CriticalState} {σ : Ω → SpinConfiguration}

omit [IsProbabilityMeasure P] in
theorem measurable_record (hσ : MeasurePreserving σ P ν.val.toMeasure) (S : Finset Site) :
    Measurable (readPattern S ∘ σ) := (reads_pattern S).measurable.comp hσ.measurable

abbrev spinSpace (hσ : MeasurePreserving σ P ν.val.toMeasure) (S : Finset Site) :=
  recordSpace P (measurable_record hσ S)

theorem spin_projection_bounded (hσ : MeasurePreserving σ P ν.val.toMeasure) (S : Finset Site)
    {u : Lp ℝ 2 P} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ᵐ ω ∂P, |u ω| ≤ C) :
    ∃ F : SpinConfiguration → ℝ, SpinLocal S F ∧ (∀ τ, |F τ| ≤ C) ∧
      (spinSpace hσ S).starProjection u =ᵐ[P] fun ω => F (σ ω) := by
  obtain ⟨g, hg, he⟩ := record_projection_bounded (measurable_record hσ S) u hC hu
  exact ⟨g ∘ readPattern S, fun x y h => congrArg g (reads_pattern S x y h),
    fun _ => hg _, he⟩

theorem spin_projection_predicts (hσ : MeasurePreserving σ P ν.val.toMeasure) (S : Finset Site)
    {T : Finset Site} {F : SpinConfiguration → ℝ} (lf : SpinLocal T F)
    {u : Lp ℝ 2 P} (hu : u =ᵐ[P] fun ω => F (σ ω)) :
    (spinSpace hσ S).starProjection u =ᵐ[P] fun ω => recordPrediction ν.val T S F (σ ω) := by
  have hf := record_projection_eq_of_sample hσ (reads_pattern S).measurable (Reads.measurable lf)
    hu (recordMean ν.val T S F)
    (fun g => recordPrediction_pair ν.val lf
      (H := g ∘ readPattern S) (fun x y h => congrArg g (reads_pattern S x y h)))
  change (recordSpace P (measurable_record hσ S)).starProjection u = _ at hf
  rw [show (spinSpace hσ S).starProjection u = _ from hf]
  exact recordMap_ae P (measurable_record hσ S) _

theorem spin_projection_dist_sq (hσ : MeasurePreserving σ P ν.val.toMeasure)
    (S A : Finset Site) {T : Finset Site} {F : SpinConfiguration → ℝ} (lf : SpinLocal T F)
    {u : Lp ℝ 2 P} (hu : u =ᵐ[P] fun ω => F (σ ω)) :
    dist ((spinSpace hσ S).starProjection u) ((spinSpace hσ A).starProjection u) ^ 2 =
      ∫ τ, (recordPrediction ν.val T S F τ - recordPrediction ν.val T A F τ)^2
        ∂ν.val.toMeasure :=
  dist_sq_of_sample hσ (Reads.measurable (recordPrediction_local ν.val T S F))
    (Reads.measurable (recordPrediction_local ν.val T A F))
    (spin_projection_predicts hσ S lf hu) (spin_projection_predicts hσ A lf hu)

end UniqueCFT.Transfer
end
