module

public import UniqueCFT.Lattice.Report.Projection.Transport
public import UniqueCFT.Lattice.Report.Projection.Source
public import UniqueCFT.Lattice.Report.Insertion.Bound

/-! Regrouping an insertion through a physical reverse block.
The identity is in the weighted Banach space, for every input in
the closed domain. It holds uniformly for all admissible readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open Projection (bracket)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {u : Space P.menu.A} {K r C : ℝ}

set_option synthInstance.maxHeartbeats 120000 in
theorem reverse_bracket (hu : u ∈ D.inputs) (hs : D.SmoothReverse u K)
    (f : (Site → P.menu.A) → ℝ) (hf : Projection.Decay r C f) (hw : w.value^2*r < 1) :
    (∑ k : Index n, bracket w a (D.reverse u (source w a (bracket w a f) k.val))) =
      ∑ k : Index n, bracket w a (D.reverse u (f ∘ Projection.shift k.val)) := by
  let g := source w a (bracket w a f) 0
  have hg := source_boxBound w a (bracket w a f) 0 (zero_box 0)
  have he (k : Index n) : source w a (bracket w a f) k.val = g ∘ Projection.shift k.val := by
    funext z
    have h := Radial.source_shift w a (bracket w a f) 0 k.val z
    rw [zero_add] at h
    exact h
  simp_rw [he]
  have hb := hf.boxBound hw
  refine Canonical.ext (a := a) (w := w)
    (Canonical.sum _ fun k _ => Canonical.bracket w.cube_decay
      (hs (hg.translated k.val)) a)
    (Canonical.sum _ fun k _ => Canonical.bracket w.cube_decay
      (hs (hb.translated k.val)) a) ?_
  intro x
  obtain ⟨M,hm⟩ := D.reaction_measurement hu hs x
  rw [map_sum,map_sum,← (D.reaction_read hu hs x hb).2]
  exact (D.reaction_read hu hs x hg).2.symm.trans (hm.source_eq a hf hw)

theorem eventually_reverse_bracket (w : Weight) (hs : w.value^3*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → ∀ {r C : ℝ} (f : (Site → P.menu.A) → ℝ),
      Projection.Decay r C f → w.value^2*r < 1 →
      (∑ k : Index n, bracket w a (D.reverse u (source w a (bracket w a f) k.val))) =
        ∑ k : Index n, bracket w a (D.reverse u (f ∘ Projection.shift k.val)) := by
  filter_upwards [eventually_smooth_reverse w hs] with n hn
  obtain ⟨_,_,hk⟩ := hn
  intro ν p P a D u hu r C f hf hw
  exact D.reverse_bracket hu (hk D hu) f hf hw

end UniqueCFT.Report.Radial.Step
end
