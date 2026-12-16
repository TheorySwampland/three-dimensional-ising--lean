module

public import UniqueCFT.Lattice.Strip.Window.Kept
public import UniqueCFT.Lattice.Strip.Window.RecordEquiv
public import UniqueCFT.Lattice.Strip.Window.Resampling

/-! Transport the moving germ projection on ordinary spin records to
the retained sectors of the two-copy resampling chart. -/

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

def unchanged (n : ℕ) (ω : α) :=
  (readPattern ((L.buffer n).volume \ (s n).sites) (observations L.copies n ω).1,
   readPattern ((L.buffer n).volume \ (t n).sites) (observations L.copies n ω).2)

theorem measurable_unchanged (n : ℕ) : Measurable (L.unchanged s t n) := by
  have h := (observations_law L.copies n).measurable
  have hm (S : Finset PlaneSite) : Measurable (readPattern S) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact ((hm _).comp h.fst).prodMk ((hm _).comp h.snd)

theorem patchSpace_eq (n : ℕ) :
    L.patchSpace s t n = recordSpace μ (L.measurable_unchanged s t n) := by
  apply Update.recordSpace_equiv _ _ ((L.buffer n).kept (s n) (t n))
  intro ω
  exact (L.buffer n).kept_read (s n) (t n) ν
    (observations L.copies n ω).1 (observations L.copies n ω).2

theorem patchSpace_limit {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    (h : GermLimit L.embed Q (fun n => recordSpace μ (L.measurable_unchanged s t n))) :
    GermLimit L.embed Q (L.patchSpace s t) :=
  Update.germLimit_congr (funext (L.patchSpace_eq s t)) h

end Realization

end UniqueCFT.StripWindow
end
