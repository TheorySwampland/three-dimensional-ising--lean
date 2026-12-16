module

public import UniqueCFT.Lattice.PlaneRecordChart
public import UniqueCFT.Lattice.PlaneRecordWord

/-!
# Exterior words with a shared register

Scalar convergence on the actual two-copy sample space suffices to
construct exterior test words. Their finite matrices are contractions
and may depend on the two measured labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber Mutual QFTModel.Ising3D

set_option synthInstance.maxSize 512

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S L : ℕ → Type*} (M : Realization P ν μ E)

abbrev Windows (P : ℕ → Pair) (n : ℕ) := Pattern (P n).first × Pattern (P n).second

/-- Strong approximation by a sequence of symmetric contractions on the
spectator indices parametrized by the observed register. -/
def LabelAction (k : ∀ n, Windows P n ≃ S n × L n) (y : E →L[ℝ] E) : Prop :=
  ∃ Y : ∀ n, L n → Generator (M.Alphabet n), StrongAction (StrongApproximation M.compare)
    (fun n => exterior (fun i => (k n i).2) (fun l => (Y n l).matrix)) y

theorem labelAction_of_scalar {k : ∀ n, Windows P n ≃ S n × L n} {y : E →L[ℝ] E}
    (Y : ∀ n, L n → Generator (M.Alphabet n))
    (h : ∀ a : E, ∃ f : ∀ n, M.Record n → M.Record n → ℝ,
      Tendsto (fun n => (M.coupled.draw n).lift (f n)) atTop (𝓝 (M.embed a)) ∧
      Tendsto (fun n => (M.coupled.draw n).lift ((M.coupled.chart n).read
        (exterior (fun i => (k n i).2) (fun l => (Y n l).matrix)
          (Update.encode (M.coupled.chart n) (f n))))) atTop (𝓝 (M.embed (y a)))) :
    M.LabelAction k y := by
  refine ⟨Y, action_of_dense M.coupled.coupling dense_univ
    (fun n => exterior_norm_le _ _ zero_le_one (fun l => (Y n l).bound)) ?_⟩
  intro a _ η hη
  obtain ⟨f, hf, hg⟩ := h a
  filter_upwards [Metric.tendsto_nhds.mp hf η hη, Metric.tendsto_nhds.mp hg η hη] with n hn hn'
  refine ⟨Update.encode (M.coupled.chart n) (f n), ?_, hn'⟩
  change dist ((M.coupled.draw n).lift
    ((M.coupled.chart n).read (Update.encode (M.coupled.chart n) (f n)))) (M.embed a) < η
  rwa [Update.read_encode]

variable [CompleteSpace E]
    {A B X Z : ℕ → Type*} [∀ n, DecidableEq (X n)] [∀ n, DecidableEq (Z n)]

/-- Both adjoints and commutation with the restricted trial family follow
from the same real symmetric matrices. -/
theorem exterior_words_label (e : ∀ n, Pattern (P n).first ≃ A n × X n)
    (f : ∀ n, Pattern (P n).second ≃ B n × Z n) {W : Set (E →L[ℝ] E)}
    (h : ∀ y ∈ W, M.LabelAction (fun n => regroup (e n) (f n)) y) :
    ExteriorWordsOn M.compare W (fun n Y => readPair (e n) (f n) Y = Y) := by
  apply ExteriorWordsOn.of_record e f
  intro y hy
  obtain ⟨Y, hu⟩ := h y hy
  refine ⟨fun n l => (Y n l).matrix, hu, ?_⟩
  have hv := adjoint_action M.coupled.coupling hu (fun n => by
    rw [exterior_adjoint]
    simp only [Generator.symm])
  simpa only [exterior_adjoint] using hv

end UniqueCFT.StripWindow.Realization
end
