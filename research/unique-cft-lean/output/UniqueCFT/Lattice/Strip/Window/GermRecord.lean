module

public import UniqueCFT.Lattice.Strip.Window.GermCompress
public import UniqueCFT.Lattice.Strip.Window.Retained
public import UniqueCFT.Lattice.Transfer.Diagonal
public import UniqueCFT.Lattice.Transfer.RecordSpace

/-! A finite time-zero read is just a relabeling of a finite bulk
observation. The product coupling uses physically independent samples
without passing to a second subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (hX : MeasurePreserving X μ ρ)

/-- Read the sample on a finite part of the zero-time plane. -/
def read (σ : ℕ → Ω → SpinConfiguration) (U : ℕ → Finset PlaneSite) (n : ℕ) :
    Ω → Pattern (U n) :=
  readPattern (U n) ∘ planeRead ∘ σ n

omit [IsProbabilityMeasure μ] in
include hσ in
theorem measurable_read (U : ℕ → Finset PlaneSite) (n : ℕ) : Measurable (read σ U n) :=
  (show Measurable (readPattern (U n)) from Measurable.of_eval fun i => measurable_pi_apply i.val).comp
    (measurable_planeRead.comp (hσ n).measurable)

def siteEquiv (U : Finset PlaneSite) : ↥U ≃ ↥(U.image planeEmbed) :=
  Equiv.ofBijective (fun i => ⟨planeEmbed i.val, Finset.mem_image_of_mem _ i.property⟩) <| by
    constructor
    · intro i j h
      exact Subtype.ext (planeEmbed_injective (congrArg Subtype.val h))
    · rintro ⟨j,hj⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨⟨i,hi⟩,rfl⟩

theorem spinSpace_eq (U : ℕ → Finset PlaneSite) (n : ℕ) :
    UniqueCFT.Transfer.spinSpace (hσ n) ((U n).image planeEmbed) =
      recordSpace μ (measurable_read hσ U n) := by
  apply Update.recordSpace_equiv _ _ (Equiv.arrowCongr (siteEquiv (U n)).symm (Equiv.refl Bool))
  intro ω
  rfl

/-- Strong limit for a moving finite read on a single copy. -/
def Limit (P : Submodule ℝ (Lp ℝ 2 ρ)) [P.HasOrthogonalProjection]
    (U : ℕ → Finset PlaneSite) : Prop :=
  GermLimit (Lp.compMeasurePreservingₗᵢ ℝ X hX) P
    (fun n => recordSpace μ (measurable_read hσ U n))

variable {hX hσ} {P Q : Submodule ℝ (Lp ℝ 2 ρ)} [P.HasOrthogonalProjection]
    [Q.HasOrthogonalProjection] {U V : ℕ → Finset PlaneSite}

omit [IsProbabilityMeasure ρ] in
theorem Limit.of_spin (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ X hX) P
    (fun n => UniqueCFT.Transfer.spinSpace (hσ n) ((U n).image planeEmbed))) :
    Limit hσ hX P U :=
  h.congr (spinSpace_eq hσ U)

/-- On a pair of independent copies the limiting record is the closed
linear span of products. -/
theorem Limit.prod (hu : Limit hσ hX P U) (hv : Limit hσ hX Q V) :
    GermLimit (Lp.compMeasurePreservingₗᵢ ℝ _ (hX.prod hX)) (productSpace P Q)
      (fun n => recordSpace (μ.prod μ) (((measurable_read hσ U n).comp measurable_fst).prodMk
        ((measurable_read hσ V n).comp measurable_snd))) :=
  GermLimit.record_prod hX hX (measurable_read hσ U) (measurable_read hσ V) hu hv

end UniqueCFT.StripWindow.Germ
end
