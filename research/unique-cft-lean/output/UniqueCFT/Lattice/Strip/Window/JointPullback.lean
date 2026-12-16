module

public import UniqueCFT.Lattice.Strip.Window.FieldRatio

/-! Pulling single-sample limits back to either component of a pair
of independent samples. Versions are fixed on the physical field, so
both components use the same limiting density function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {Ω Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ρ : Measure Z} [IsFiniteMeasure ρ]

theorem pullback_measure {f : ℕ → Ω → ℝ} {u : Ω → ℝ} {π : Z → Ω}
    (hπ : MeasurePreserving π ρ μ) (hm : ∀ n, Measurable (f n))
    (hf : TendstoInMeasure μ f atTop u) :
    TendstoInMeasure ρ (fun n => f n ∘ π) atTop (u ∘ π) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((hm n).comp hπ.measurable).aestronglyMeasurable)).mpr
  intro k hk
  obtain ⟨l, hl, ht⟩ := (hf.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨l, hl, hπ.quasiMeasurePreserving.ae ht⟩

variable {ι : Type*} [DecidableEq ι] {m : MeasurableSpace Ξ}
    {X : Ω → Ξ} {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {S E F : ℕ → Finset ι}

theorem FieldRatio.pullback (q : FieldRatio ν μ m X σ S E F) {π : Z → Ω}
    (hπ : MeasurePreserving π ρ μ) (hσ : ∀ n, Measurable (σ n)) :
    TendstoInMeasure ρ (fun n z => ratio ν (S n) (E n) (F n) (σ n (π z))) atTop
      (fun z => q.value (X (π z))) :=
  pullback_measure (f := fun n ω => ratio ν (S n) (E n) (F n) (σ n ω))
    (u := q.value ∘ X) hπ (fun n =>
      (measurable_ratio ν (S n) (E n) (F n)).comp (hσ n)) q.tendsto

end Likelihood

end UniqueCFT.StripWindow
end
