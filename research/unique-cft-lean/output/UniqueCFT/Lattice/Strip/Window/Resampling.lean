module

public import UniqueCFT.Lattice.Strip.Window.Patch
public import UniqueCFT.Lattice.Strip.Window.ResampleLimit

/-! Local resampling on a sequence of actual exterior spin records.
The comparison with the continuum generator uses the same embeddings
and the same independent pair of samples as the two-copy trial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

namespace Realization

set_option synthInstance.maxSize 512

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Realization P ν μ E)
    (s : ∀ n, Patch ((L.buffer n).volume \ (P n).first))
    (t : ∀ n, Patch ((L.buffer n).volume \ (P n).second))

/-- Exterior correction evaluated in the two actual field copies. -/
def patchFactor : ℕ → α → ℝ :=
  Update.factor (fun n => (L.buffer n).separatePatch (s n) (t n))
    (fun n => (L.buffer n).patchProb (s n) (t n) ν) L.coupled.chart L.coupled.draw

/-- The subspace of functions of all spins left unchanged. -/
abbrev patchSpace (n : ℕ) :=
  Update.retainedSpace ((L.buffer n).separatePatch (s n) (t n))
    (L.coupled.chart n) (L.coupled.draw n)

theorem approximates_resample
    {K : ℝ} {g : α → ℝ} {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {M : E →L[ℝ] E}
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |L.patchFactor s t n ω| ≤ K)
    (ht : TendstoInMeasure μ (L.patchFactor s t) atTop g)
    (hg : GermLimit L.embed Q (L.patchSpace s t))
    (hM : ∀ a, L.embed (M a) =ᵐ[μ] fun ω => g ω * L.embed a ω) :
    L.Approximates (fun n => (L.buffer n).resample (s n) (t n) ν)
      (M.comp (Q.starProjection.comp M)) := by
  refine ⟨Set.univ, dense_univ, ?_⟩
  intro a _ η hη
  obtain ⟨f, hf⟩ := L.recover a
  have hu := Update.resample_tendsto
    (fun n => (L.buffer n).separatePatch (s n) (t n))
    (fun n => (L.buffer n).patchProb (s n) (t n) ν) L.coupled.chart L.coupled.draw
    (fun n d i => ((L.buffer n).patchProb_pos (s n) (t n) ν d i).le)
    (fun n => (L.buffer n).sum_patchProb (s n) (t n) ν)
    hK hb ht hg hM (f := f) (x := a) hf
  filter_upwards [Metric.tendsto_nhds.mp hf η hη, Metric.tendsto_nhds.mp hu η hη]
    with n hn hn'
  exact ⟨f n, hn, hn'⟩

end Realization

end UniqueCFT.StripWindow
end
