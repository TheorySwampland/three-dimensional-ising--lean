module

public import UniqueCFT.Lattice.Report.Speed.Residue
public import UniqueCFT.Lattice.Report.Speed.Relocate

/-! Reindex the full reverse derivative as finitely many translates
of the fine density and one translate of the coarse response. Each
summed change is exactly a reading in the radial space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step.Realized

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {W : Allowed P s} {Y : Allowed P (s*n)} (hy : D.Realized W Y)
    (x : Site → P.menu.A) (h : Space P.menu.A) {C r : ℝ}

include hy

theorem fine_reindex (hw : w.value^2*r < 1)
    (hf : ∀ k : Index n, Projection.Decay r C
      (W.reverse D.positive (D.gain (W.radial w a)) D.slot a (source w a h k.val))) :
    (∑' i : Site, D.fineTerm (W.radial w a) x h i) =
      ∑ k : Index n, read w x (Projection.bracket w a
        (W.reverse D.positive (D.gain (W.radial w a)) D.slot a (source w a h k.val))) := by
  refine sum_by_bracket D.positive a x hw (f := fun k =>
    W.reverse D.positive (D.gain (W.radial w a)) D.slot a (source w a h k.val)) hf ?_
  intro k i
  rw [fineTerm,hy.source_shift,hy.source_shift]
  rfl

theorem rule_reindex (hw : w.value^2*r < 1)
    (hf : Projection.Decay r C (fun y => W.reverse D.positive (D.gain (W.radial w a))
      D.slot a (D.response y (W.radial w a) h 0) y)) :
    (∑' i : Site, D.ruleTerm (W.radial w a) x h i) =
      read w x (Projection.bracket w a (fun y =>
        W.reverse D.positive (D.gain (W.radial w a)) D.slot a
          (D.response y (W.radial w a) h 0) y)) := by
  rw [hf.read_bracket hw]
  refine tsum_congr fun i => ?_
  rw [ruleTerm,hy.response_shift,hy.response_shift]
  rfl

end UniqueCFT.Report.Radial.Step.Realized
end
