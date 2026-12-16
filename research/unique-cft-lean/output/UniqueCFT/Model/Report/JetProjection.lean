module

public import UniqueCFT.Model.Report.JetChart
public import UniqueCFT.Lattice.Report.Arc.TaylorValue
public import UniqueCFT.Lattice.Report.Arc.RelabelReport
public import UniqueCFT.Lattice.Report.Projection.ReadPull
import Mathlib.Tactic.Linarith

/-! The input projection acts trivially on a reversal-fixed jet.
The embedded coefficients of such a jet have reversal-invariant
log differences. -/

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

omit [FiniteDimensional ℝ A] in
theorem spin_of_rotated (hr : M.rotate.toLinearMap.baseChange A q = q) :
    (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w
      (M.J.toLinearMap.baseChange A q) := by
  intro l x c d
  have hs : M.rotate (coefficient l q) = coefficient l q := by
    simpa only [coefficient_baseChange,ContinuousLinearMap.coe_coe] using congrArg (coefficient l) hr
  let u := M.J (coefficient l q)
  have hu : Projection.symmetry P w a u = u := (M.rotate_embed _).symm.trans (congrArg M.J hs)
  have ht (r : P.menu.A) :
      read w (Function.update (P.menu.flip ∘ x) 0 (P.menu.flip r)) u -
        read w (P.menu.flip ∘ Function.update x 0 a) u = read w (Function.update x 0 r) u := by
    have he := Projection.read_symmetry (P := P) w a (Function.update x 0 r) u
    rw [hu,Function.update_idem,Projection.Recoding.update_turn,smul_eq_mul] at he
    linarith
  rw [coefficient_baseChange]
  have hh := congrArg₂ (· - ·) (ht c) (ht d)
  rw [sub_sub_sub_cancel_right] at hh
  exact hh

theorem project_raw (hq : coefficient b.residue.toLinearMap q = M.x)
    (hr : M.rotate.toLinearMap.baseChange A q = q) :
    taylorValue b q M.R = M.rotate.toLinearMap.baseChange A (taylorValue b q M.raw) := by
  have hrx : M.rotate (coefficient b.residue.toLinearMap q) = coefficient b.residue.toLinearMap q := by
    simpa only [coefficient_baseChange,ContinuousLinearMap.coe_coe] using
      congrArg (coefficient b.residue.toLinearMap) hr
  have ha : AnalyticAt ℝ M.raw (coefficient b.residue.toLinearMap q) := hq.symm ▸ M.raw_analytic
  have hc : AnalyticAt ℝ M.R (coefficient b.residue.toLinearMap q) := hq.symm ▸ M.analytic
  apply tensor_ext
  intro l L
  let G := L.comp M.rotate
  have hg : AnalyticAt ℝ (G ∘ M.raw) (M.rotate (coefficient b.residue.toLinearMap q)) := by
    rw [hrx]
    exact (G.analyticAt _).comp ha
  rw [taylorValue_read b q hc,coefficient_baseChange]
  change l (taylor b q (L ∘ M.R)) = G (coefficient l (taylorValue b q M.raw))
  rw [taylorValue_read b q ha,M.formula]
  change l (taylor b q ((G ∘ M.raw) ∘ M.rotate)) = _
  rw [taylor_comp b q M.rotate hg,hr]

end UniqueCFT.Report.Radial.JetChart
end
