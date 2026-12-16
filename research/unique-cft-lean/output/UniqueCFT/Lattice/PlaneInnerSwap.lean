module

public import UniqueCFT.Lattice.PlaneInnerReplace

/-! An interior update is a switched exterior update on exactly the
same samples. This gives a pointwise identity of scalar observations
for arbitrary trial inputs, including off-diagonal trials. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Kosaki Kosaki.Fiber QFTModel.Ising3D MeasureTheory

set_option synthInstance.maxSize 1024

namespace Buffer

variable {p : Pair} (b : Buffer p) (ν : CriticalState)
    (s : Patch p.first) (t : Patch p.second)

private theorem exists_read {U : Finset PlaneSite} (x : Pattern U) :
    ∃ a, readPattern U a = x := by
  refine ⟨Mixing.extendSpin U x, funext fun i => ?_⟩
  simp [readPattern, Mixing.extendSpin, i.prop]

theorem scalar_flip (f : Pattern b.volume → Pattern b.volume → ℝ) :
    (b.chart ν).read (act (b.Boundary × b.Extra) (Pair.innerGenerator s t ν).matrix
      (Update.encode (b.chart ν) f)) =
    Update.scalar (b.flip.chart ν)
      (b.flip.resample (s.enlarge b.inner_left) (t.enlarge b.inner_right) ν).matrix f := by
  rw [Update.read_interior, Pair.innerGenerator, resample]
  let l := s.enlarge b.inner_left
  let r := t.enlarge b.inner_right
  refine Update.scalar_chart_eq (Update.transposeChart (b.chart ν)) (Pair.innerSplit s t)
    (Pair.innerProb s t ν) (b.flip.chart ν) (b.flip.separatePatch l r)
    (b.flip.patchProb l r ν) (fun d i => (Pair.innerProb_pos s t ν d i).le)
    (Pair.sum_innerProb s t ν)
    (fun d i => (b.flip.patchProb_pos l r ν d i).le) (b.flip.sum_patchProb l r ν)
    (b.amplitude_flip ν) ?_ ?_ f
  · rintro ⟨a,z⟩ i
    obtain ⟨x, rfl⟩ := exists_read a
    obtain ⟨y, rfl⟩ := exists_read z
    exact (b.innerReplace_read ν s t x y i).trans (b.flippedReplace_read ν s t x y i).symm
  · rintro ⟨a,z⟩ i
    obtain ⟨x, rfl⟩ := exists_read a
    obtain ⟨y, rfl⟩ := exists_read z
    exact b.coefficient_flip ν s t x y i

end Buffer

namespace Realization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Realization P ν μ E)

/-- Swap only the two tested windows. Both original fields, the ambient
volume and the coupling remain fixed. -/
abbrev flip : Realization (fun n => (P n).flip) ν μ E where
  buffer n := (M.buffer n).flip
  copies := M.copies
  embed := M.embed
  vacuum := M.vacuum
  unit := M.unit
  recover := M.recover

end Realization
end UniqueCFT.StripWindow
end
