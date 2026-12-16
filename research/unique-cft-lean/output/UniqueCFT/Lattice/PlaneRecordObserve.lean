module

public import UniqueCFT.Lattice.PlaneRecordFactor
public import UniqueCFT.Lattice.PlaneRecordMultiply

/-!
# From observed likelihoods to exterior mixed trials

The patch generator tests the same conditional probabilities as an
ordinary update with an enlarged reference ring. Its norm bound and
adjoint on the original finite trial space follow from the register
decomposition. The remaining localization condition is continuous.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber Mutual QFTModel.Ising3D

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T L R : ℕ → Finset PlaneSite}
    (M : Realization P ν μ E)
    (hl : ∀ n, Disjoint (S n) (L n)) (hu : ∀ n, S n ∪ L n = (P n).first)
    (hr : ∀ n, Disjoint (T n) (R n)) (hv : ∀ n, T n ∪ R n = (P n).second)
    (s : ∀ n, Patch ((M.buffer n).volume \ (P n).first))
    (t : ∀ n, Patch ((M.buffer n).volume \ (P n).second))

/-- Visible sites are specified by the same product coordinates as the trial. -/
def recordSplit (n : ℕ) : Windows P n ≃
    (Pattern (S n) × Pattern (T n)) × (Pattern (L n) × Pattern (R n)) :=
  regroup (split (hl n) (hu n)) (split (hr n) (hv n))

theorem record_subset {U V X : Finset PlaneSite} (h : U ∪ V = X) : V ⊆ X :=
  h ▸ Finset.subset_union_right

/-- Inverse likelihoods evaluated on the actual two copies, with the
classical records added to the reference rings. -/
def observedFactor (hu : ∀ n, S n ∪ L n = (P n).first)
    (hv : ∀ n, T n ∪ R n = (P n).second) (n : ℕ) (ω : α) : ℝ :=
  (M.buffer n).labelRatio (s n) (t n) ν (record_subset (hu n)) (record_subset (hv n))
    (observations M.copies n ω).1 (observations M.copies n ω).2

theorem labelAction_of_likelihood
    {K : ℝ} {g : α → ℝ} {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {m : E →L[ℝ] E}
    (hK : 0 ≤ K)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |M.observedFactor s t hu hv n ω| ≤ K)
    (ht : TendstoInMeasure μ (M.observedFactor s t hu hv) atTop g)
    (hg : GermLimit M.embed Q (M.patchSpace s t))
    (hm : ∀ a, M.embed (m a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.LabelAction (recordSplit hl hu hr hv) (m.comp (Q.starProjection.comp m)) := by
  let p n := (M.buffer n).labelPatchProb (s n) (t n) ν
    (record_subset (hu n)) (record_subset (hv n))
  have he : M.labelFactor (recordSplit hl hu hr hv) s t p = M.observedFactor s t hu hv := by
    funext n ω
    exact (M.buffer n).labelCorrection_read (s n) (t n) ν (record_subset (hu n)) (record_subset (hv n))
      (recordSplit hl hu hr hv n) (fun _ _ => rfl)
      (observations M.copies n ω).1 (observations M.copies n ω).2
  apply M.labelAction_resample (recordSplit hl hu hr hv) s t p
    (fun n d i => ((M.buffer n).labelPatchProb_pos (s n) (t n) ν _ _ d i).le)
    (fun n => (M.buffer n).sum_labelPatchProb (s n) (t n) ν _ _) hK _ _ hg hm
  · rwa [he]
  · rwa [he]

variable [CompleteSpace E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {A B : VonNeumannAlgebra H}

/-- Mixed outer localization from conditional updates and multiplication,
or any other family admitting symmetric label-dependent approximants. -/
theorem recordExterior_of_labels {W : Set (E →L[ℝ] E)}
    (hd : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M.model
      (StrongApproximation M.compare) δ))
    (hw : ∀ y ∈ W, M.LabelAction (recordSplit hl hu hr hv) y)
    (hc : ∀ x ∈ Set.centralizer W, Nonempty (ComparisonWords M.model
      (StrongApproximation M.compare) x M.vacuum Ω A B)) :
    M.RecordExterior (fun n => split (hl n) (hu n)) (fun n => split (hr n) (hv n)) Ω A B :=
  ⟨hd, W, M.exterior_words_label _ _ hw, hc⟩

end UniqueCFT.StripWindow.Realization
end
