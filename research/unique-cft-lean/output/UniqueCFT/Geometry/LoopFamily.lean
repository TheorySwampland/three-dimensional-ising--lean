module

public import UniqueCFT.Geometry.LoopColumn
public import UniqueCFT.Geometry.LoopExperiment
public import UniqueCFT.Geometry.LoopWindow

/-! Passage from equality of fixed-angle observations to the difference
of two moving endpoint tests. Only the unweighted fixed-shell bound
is needed for the deleted caps, with the mesh limit taken first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Real Set
open scoped Topology

/-- The only uniform estimate is a common constant in the unweighted
shell bound (82). For each fixed shell a separate late-mesh threshold
is permitted. -/
structure LoopFamily (Ω X : Type*) [MeasurableSpace Ω] {ι κ : Type*}
    (l : Filter ι) (m : Filter κ) (y : ι × κ → ℝ) where
  column : κ → LoopColumn Ω X
  η : ι → ℝ
  C : ℝ
  small : Tendsto η l (𝓝[>] 0)
  nonneg : 0 ≤ C
  shells : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ k in m, (column k).shell b ≤ C
  measured : ∀ᶠ ij in l.curry m, (column ij.2).Sample (η ij.1) (y ij)

variable {Ω X Ω' X' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {l : Filter ι} {m : Filter κ} {y z : ι × κ → ℝ}

namespace LoopFamily

/-- The observable at a fixed interior cutoff. -/
def fixed (p : LoopFamily Ω X l m y) (k : κ) (b : ℝ) : ℝ := (p.column k).fixed b

def window (p : LoopFamily Ω X l m y) : WindowControl l m p.fixed y p.C where
  lo i := p.η i / 4
  hi i := p.η i / 3
  lo_pos := (p.small.eventually self_mem_nhdsWithin).mono fun _ hi =>
    div_pos hi (by norm_num)
  small := by
    simpa using (tendsto_nhdsWithin_iff.mp p.small).1.div_const 3
  nonneg := p.nonneg
  mono := Eventually.of_forall fun k => (p.column k).mono
  shells := by
    filter_upwards [p.shells, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)] with b h (hb : 0 < b) (hu : b < π)
    filter_upwards [h] with k hk
    rw [mul_comm p.C]
    exact ((p.column k).increment ⟨hb, hu.le⟩).trans (mul_le_mul_of_nonneg_left hk hb.le)
  measured := by
    have ht : Tendsto (Prod.fst : ι × κ → ι) (l.curry m) l := tendsto_fst.mono_left curry_le_prod
    have he : Ioc (0 : ℝ) π ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT pi_pos
    filter_upwards [p.measured, (p.small.comp ht).eventually he] with ij h hη
    exact h.bounds hη

theorem difference (p : LoopFamily Ω X l m y) (p' : LoopFamily Ω' X' l m z)
    (he : ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun k => p.fixed k b - p'.fixed k b) m (𝓝 0)) :
    Tendsto (fun ij => y ij - z ij) (l.curry m) (𝓝 0) :=
  p.window.difference p'.window he

end LoopFamily

/-- The remaining observation input concerns only two fixed-angle
entropy and interior-pressure readings on the late-mesh filter. -/
theorem LoopExperiment.difference_of_fixed {A A' : Type*}
    [MeasurableSpace A] [MeasurableSpace A'] {M N : ι × κ → ℝ}
    (e : LoopExperiment A (l.curry m) M) (e' : LoopExperiment A' (l.curry m) N)
    (p : LoopFamily Ω X l m e.observable) (p' : LoopFamily Ω' X' l m e'.observable)
    (he : ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun k => p.fixed k b - p'.fixed k b) m (𝓝 0)) :
    Tendsto (fun ij => M ij - N ij) (l.curry m) (𝓝 0) :=
  e.difference e' (p.difference p' he)

end UniqueCFT.Geometry
end
