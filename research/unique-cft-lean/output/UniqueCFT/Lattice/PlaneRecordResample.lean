module

public import UniqueCFT.Lattice.PlaneRecordAction
public import UniqueCFT.Lattice.PlaneRecordSpace
public import UniqueCFT.Lattice.Strip.Window.Resampling

/-!
# Exterior resampling with a visible spin register

Only the numerator of the correction sees the added record. The germ
projection is the very same one used by an unmeasured two-copy trial.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber QFTModel.Ising3D

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S L : ℕ → Type*}
    (M : Realization P ν μ E)
    (k : ∀ n, Windows P n ≃ S n × L n)
    (s : ∀ n, Patch ((M.buffer n).volume \ (P n).first))
    (t : ∀ n, Patch ((M.buffer n).volume \ (P n).second))
    (p : ∀ n, ((s n).Fixed × (t n).Fixed) × L n →
      (Pattern (s n).sites × Pattern (t n).sites) → ℝ)

/-- The reference conditional law includes the observed label on each copy. -/
def labelFactor : ℕ → α → ℝ :=
  Update.factor (fun n => Update.retainLabel
    ((M.buffer n).separatePatch (s n) (t n)) (L n)) p
    (fun n => Update.labelChart (k n) (M.coupled.chart n)) M.coupled.draw

theorem labelFactor_eq (n : ℕ) (ω : α) :
    M.labelFactor k s t p n ω =
      let a := (M.coupled.draw n).left ω
      let b := (M.coupled.draw n).right ω
      let l := (k n (((M.coupled.chart n).e.symm (a,b)).2)).2
      Update.correction ((M.buffer n).separatePatch (s n) (t n)) (fun r => p n (r,l))
        (M.coupled.chart n) a b :=
  Update.label_correction _ _ _ _ _ _

variable [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)]
    [∀ n, MeasurableSpace (L n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (L n)] [∀ n, MeasurableSingletonClass (S n)]

theorem labelAction_resample
    {K : ℝ} {g : α → ℝ} {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {m : E →L[ℝ] E}
    (hp : ∀ n d i, 0 ≤ p n d i) (hs : ∀ n d, ∑ i, p n d i = 1)
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |M.labelFactor k s t p n ω| ≤ K)
    (ht : TendstoInMeasure μ (M.labelFactor k s t p) atTop g)
    (hg : GermLimit M.embed Q (M.patchSpace s t))
    (hm : ∀ a, M.embed (m a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.LabelAction k (m.comp (Q.starProjection.comp m)) := by
  let e n := (M.buffer n).separatePatch (s n) (t n)
  let C n := Update.labelChart (k n) (M.coupled.chart n)
  have he : (fun n => Update.retainedSpace (Update.retainLabel (e n) (L n)) (C n)
      (M.coupled.draw n)) = M.patchSpace s t := by
    funext n
    exact Update.label_retainedSpace _ _ _ _
  apply M.labelAction_of_scalar (fun n => Update.labelConditional (e n) (p n))
  intro a
  obtain ⟨f,hf⟩ := M.recover a
  refine ⟨f, hf, ?_⟩
  have hu := Update.resample_tendsto (fun n => Update.retainLabel (e n) (L n)) p
    C M.coupled.draw hp hs hK hb ht (Update.germLimit_congr he hg) hm (f := f) (x := a) hf
  refine hu.congr fun n => ?_
  rw [Update.read_exterior_conditional _ _ _ _ (hp n) (hs n), Update.read_encode]

end UniqueCFT.StripWindow.Realization
end
