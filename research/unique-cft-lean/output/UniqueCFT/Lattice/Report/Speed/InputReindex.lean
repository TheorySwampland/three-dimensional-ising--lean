module

public import UniqueCFT.Lattice.Report.Speed.InputShift
public import UniqueCFT.Lattice.Report.Speed.Residue

/-! On the closed radial domain the two derivative series regroup
into the n³ central fine readings and one central response. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {u : Space P.menu.A} (hu : u ∈ D.inputs) (x : Site → P.menu.A)
    (h : Space P.menu.A) {C r : ℝ}

include hu

theorem fine_reindex (hw : w.value^2*r < 1)
    (hf : ∀ k : Index n, Projection.Decay r C (D.reverse u (source w a h k.val))) :
    (∑' i : Site, D.fineTerm u x h i) =
      ∑ k : Index n, read w x (Projection.bracket w a
        (D.reverse u (source w a h k.val))) := by
  refine sum_by_bracket D.positive a x hw (f := fun k =>
    D.reverse u (source w a h k.val)) hf ?_
  intro k i
  rw [fineTerm,D.input_source_shift hu,D.input_source_shift hu]
  rfl

theorem rule_reindex (hw : w.value^2*r < 1)
    (hf : Projection.Decay r C (fun y => D.reverse u (D.response y u h 0) y)) :
    (∑' i : Site, D.ruleTerm u x h i) =
      read w x (Projection.bracket w a (fun y => D.reverse u (D.response y u h 0) y)) := by
  refine Eq.trans ?_ (hf.read_bracket hw a x).symm
  exact tsum_congr fun i => congrArg₂ (· - ·) (D.input_rule_shift hu h i x)
    (D.input_rule_shift hu h i (changed a x))

end UniqueCFT.Report.Radial.Step
end
