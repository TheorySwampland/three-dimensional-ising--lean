module

public import UniqueCFT.Lattice.PlaneInnerSwap
public import UniqueCFT.Lattice.PlaneInnerPreserve
public import UniqueCFT.Lattice.PlaneRecordAction

/-!
# Strong approximation of the interior matrix generators

Each local update on a measured pair of windows is a true counting-basis
matrix. The isometry, the coupled observations and the trial Hilbert
space are those of the original unswitched realization.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber QFTModel.Ising3D ContinuousLinearMap

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Realization P ν μ E)

/-- Strong convergence on the two-copy coupling, also for the adjoints. -/
structure InnerAction (Y : ∀ n, Matrix (Windows P n) (Windows P n) ℝ) (y : E →L[ℝ] E) : Prop where
  strong : StrongAction (StrongApproximation M.compare)
    (fun n => act (M.Alphabet n) (Y n)) y
  strongAdjoint : StrongAction (StrongApproximation M.compare)
    (fun n => adjoint (act (M.Alphabet n) (Y n))) (adjoint y)

theorem innerAction_of_scalar (Y : ∀ n, Generator (Windows P n)) {y : E →L[ℝ] E}
    (h : ∃ D : Set E, Dense D ∧ ∀ a ∈ D, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ f : M.Record n → M.Record n → ℝ,
      dist ((M.coupled.draw n).lift f) (M.embed a) < η ∧
      dist ((M.coupled.draw n).lift ((M.coupled.chart n).read
        (act (M.Alphabet n) (Y n).matrix (Update.encode (M.coupled.chart n) f))))
          (M.embed (y a)) < η) :
    M.InnerAction (fun n => (Y n).matrix) y := by
  obtain ⟨D,hd,hg⟩ := h
  have ha : StrongAction (StrongApproximation M.compare)
      (fun n => act (M.Alphabet n) (Y n).matrix) y := by
    apply action_of_dense M.coupled.coupling hd
      (fun n => (act_norm_le _ _).trans (Y n).bound)
    intro a ha η hη
    filter_upwards [hg a ha η hη] with n hn
    obtain ⟨f,hf,hu⟩ := hn
    refine ⟨Update.encode (M.coupled.chart n) f, ?_, hu⟩
    change dist ((M.coupled.draw n).lift
      ((M.coupled.chart n).read (Update.encode (M.coupled.chart n) f))) (M.embed a) < η
    rwa [Update.read_encode]
  exact ⟨ha, adjoint_action M.coupled.coupling ha (fun n => by
    rw [← act_transpose, (Y n).symm])⟩

variable (s : ∀ n, Patch (P n).first) (t : ∀ n, Patch (P n).second)

abbrev flipLeft (n : ℕ) := (s n).enlarge (M.buffer n).inner_left
abbrev flipRight (n : ℕ) := (t n).enlarge (M.buffer n).inner_right

theorem innerAction_of_flip {y : E →L[ℝ] E}
    (h : M.flip.Approximates
      (fun n => (M.buffer n).flip.resample (M.flipLeft s n) (M.flipRight t n) ν) y) :
    M.InnerAction (fun n => (Pair.innerGenerator (s n) (t n) ν).matrix) y := by
  obtain ⟨D,hd,hg⟩ := h
  refine M.innerAction_of_scalar (fun n => Pair.innerGenerator (s n) (t n) ν)
    ⟨D,hd,fun a ha η hη => ?_⟩
  filter_upwards [hg a ha η hη] with n hn
  obtain ⟨f,hf,hu⟩ := hn
  refine ⟨f,hf,?_⟩
  change dist ((M.coupled.draw n).lift (((M.buffer n).chart ν).read
    (act ((M.buffer n).Boundary × (M.buffer n).Extra) (Pair.innerGenerator (s n) (t n) ν).matrix
      (Update.encode ((M.buffer n).chart ν) f)))) (M.embed (y a)) < η
  rw [Buffer.scalar_flip]
  exact hu

theorem innerAction_resample
    {K : ℝ} {g : α → ℝ} {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {m : E →L[ℝ] E}
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ,
      |M.flip.patchFactor (M.flipLeft s) (M.flipRight t) n ω| ≤ K)
    (ht : TendstoInMeasure μ (M.flip.patchFactor (M.flipLeft s) (M.flipRight t)) atTop g)
    (hg : GermLimit M.embed Q (M.flip.patchSpace (M.flipLeft s) (M.flipRight t)))
    (hm : ∀ a, M.embed (m a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.InnerAction (fun n => (Pair.innerGenerator (s n) (t n) ν).matrix)
      (m.comp (Q.starProjection.comp m)) :=
  M.innerAction_of_flip s t
    (M.flip.approximates_resample (M.flipLeft s) (M.flipRight t) hK hb ht hg hm)

end UniqueCFT.StripWindow.Realization
end
