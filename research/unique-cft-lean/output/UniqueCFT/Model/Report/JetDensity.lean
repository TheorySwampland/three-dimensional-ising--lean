module

public import UniqueCFT.Model.Report.JetDot
public import UniqueCFT.Model.Report.JetCenter
public import UniqueCFT.Lattice.Report.Arc.Wide.Replacement
public import UniqueCFT.Lattice.Report.Arc.InsertionDensity
public import UniqueCFT.Lattice.Report.Arc.PosteriorUnit
public import UniqueCFT.Lattice.Report.Arc.ShiftRule
public import UniqueCFT.Lattice.Report.Arc.ProjectLimit

/-! Any spin-even representative of the tangent to a stationary
arc represents its own transported insertion. In particular the
difference is a rapid zero, as required for the response identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Arc
open scoped TensorProduct Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Z : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D Z q₀)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (H : Differential A B) (q : A ⊗[ℝ] M.E)
    (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (hr : M.rotate.toLinearMap.baseChange A q = q)
    (hf : taylorValue b q M.R = q)
    {V : Local B P.menu.A}
    (hV : Ratio w a V (H.dot.rTensor _ (M.embedArc q)))
    (hS : (tableSpin P.menu.flip).baseChange B V = V)

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

include hq hu hc ho hr hf hV hS

theorem arc_transport :
    let t := H.project.toLinearMap.rTensor _ (M.embedArc q)
    let T := report b D (M.embedArc q)
    let R := Posterior.reverse w a t (T.project c H.project)
    let I := H.insertion c T R 0 (unit B P.menu.A)
    Ratio w a (transported n R V I) (H.dot.rTensor _ (M.embedArc q)) := by
  intro t T R I
  have ht : Resampling.RegularEnergy w a t := by
    intro l
    rw [show t = H.project.toLinearMap.rTensor _ (M.embedArc q) from rfl,coefficient_apply]
    exact hc _
  have hs : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w t := by
    intro l
    rw [show t = H.project.toLinearMap.rTensor _ (M.embedArc q) from rfl,coefficient_apply]
    exact M.spin_of_rotated q hr _
  have h : Posterior.Solved w a t (T.project c H.project) :=
    (M.report_solved b q hq hu hc ho).project c H.project
  have hp : ∀ X, (tableSpin P.menu.flip).baseChange B (R X) =
      R ((tableSpin P.menu.flip).baseChange B X) := by
    rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
    refine h.relabel (ho := ho) ht hs ?_
    unfold T
    rw [report_project_eq]
    exact report_spin c D _ ho
  have hi : (tableSpin P.menu.flip).baseChange B I = I := by
    rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
    exact H.insertion_relabel_zero c (report_spin b D _ ho) hp
  have he : spinAverage P.menu.flip (transported n R V I) = transported n R V I := by
    have hx : (tableSpin P.menu.flip).baseChange B (transported n R V I) =
        transported n R V I := by
      rw [transported,map_add,hp,map_sum]
      simp only [spin_shift,hS,hi]
    rw [spinAverage,hx,←two_smul ℝ,smul_smul]
    norm_num
  rw [← he]
  exact Wide.replace_root ho.pos (h.shift ht ho) h.reverse_unit hV P.menu.flip
    (M.arc_density b c H q hq hu hc ho hr hf)

theorem arc_zero :
    let t := H.project.toLinearMap.rTensor _ (M.embedArc q)
    let T := report b D (M.embedArc q)
    let R := Posterior.reverse w a t (T.project c H.project)
    RapidZero a (transported n R V (H.insertion c T R 0 (unit B P.menu.A)) - V) :=
  (M.arc_transport b c H q hq hu hc ho hr hf hV hS).sub hV

end UniqueCFT.Report.Radial.JetChart
end
