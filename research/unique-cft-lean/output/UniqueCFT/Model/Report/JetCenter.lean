module

public import UniqueCFT.Model.Report.JetOrigin
public import UniqueCFT.Model.Report.JetProjection
public import UniqueCFT.Lattice.Report.Arc.OriginLaw
public import UniqueCFT.Lattice.Report.Arc.CenterCell
import Mathlib.Tactic.Ring

/-! On a fixed finite-order arc, the log output of the true posterior
coincides with the input at every reading. Thus all word laws and the
induced map on the invisible submodule hold for the same arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Filter Null QFTModel.Ising3D Arc
open scoped TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

theorem report_solved (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n) :
    let u := M.J.toLinearMap.baseChange A q
    Posterior.Solved w a u (report b D u) := by
  apply Posterior.solved_report D _ hc.compatible ho
  rw [Resampling.realPart,coefficient_baseChange,ContinuousLinearMap.coe_coe,hq,M.point]
  exact hu

theorem raw_reversal (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (x : Site → P.menu.A) :
    M.rawRead b q (P.menu.flip ∘ x) - M.rawRead b q (P.menu.flip ∘ Function.update x 0 a) =
      M.rawRead b q x := by
  have he := (M.origin b q hq hu hc.compatible ho).relabel
    (M.report_solved b q hq hu hc ho) hc (M.spin_of_rotated q hr)
    (report_spin b D _ ho) x a
  rw [M.raw_normalized b q hq] at he
  have he₂ := congrArg Neg.neg he
  rw [neg_sub,neg_sub,sub_zero] at he₂
  exact he₂

theorem fixed_coordinates (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (hf : taylorValue b q M.R = q) :
    Output.Coordinates w (M.J.toLinearMap.baseChange A q) (M.rawRead b q) := by
  intro l x
  have h (y : Site → P.menu.A) :
      read w y (M.J (coefficient l (taylorValue b q M.raw))) = l (M.rawRead b q y) := by
    have he := M.raw_coordinates b q hq l y
    rw [coefficient_baseChange] at he
    exact he
  have he : coefficient l q = M.rotate (coefficient l (taylorValue b q M.raw)) := by
    rw [M.project_raw b q hq hr] at hf
    simpa only [coefficient_baseChange,ContinuousLinearMap.coe_coe] using congrArg (coefficient l) hf.symm
  rw [coefficient_baseChange,ContinuousLinearMap.coe_coe,he,M.rotate_embed,Projection.read_symmetry,
    h,h,h,←map_sub,M.raw_reversal b q hq hu hc ho hr,smul_eq_mul]
  ring

theorem cellLaw (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (hf : taylorValue b q M.R = q) :
    let u := M.J.toLinearMap.baseChange A q
    Posterior.CellLaw w a u u (report b D u) :=
  (M.origin b q hq hu hc.compatible ho).cell (M.report_solved b q hq hu hc ho) hc hc
    (M.fixed_coordinates b q hq hu hc ho hr hf) ho

end UniqueCFT.Report.Radial.JetChart
end
