module

public import UniqueCFT.Model.Report.JetOrigin
public import UniqueCFT.Model.Report.Spatial.Sector
public import UniqueCFT.Lattice.Report.Arc.Output.Consistent
public import UniqueCFT.Lattice.Report.Arc.RelabelReport
public import UniqueCFT.Lattice.Report.Arc.PosteriorLimit

/-! The actual raw chart preserves the normalized, compatible,
spin- and cube-invariant sector over every finite coefficient
algebra. Only the real base point is required to be a physical input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Arc Spatial
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n)

include hq hu hc ho

theorem raw_solved :
    let u := M.J.toLinearMap.baseChange A q
    Posterior.Solved w a u (report b D u) := by
  intro u
  refine Posterior.solved_report D ?_ hc.compatible ho
  rw [Resampling.realPart,show u = M.J.toLinearMap.baseChange A q from rfl,
    coefficient_baseChange,ContinuousLinearMap.coe_coe,hq,M.point]
  exact hu

theorem raw_consistent :
    Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A (taylorValue b q M.raw)) :=
  (M.origin b q hq hu hc.compatible ho).consistent (M.raw_solved b q hq hu hc ho)
    hc ho (M.raw_coordinates b q hq)

theorem raw_spatial (G : MenuAction Cube.action P.menu) (g : Cube)
    (hg : (Cube.action.relabel G.act g).SymmetricRing w (M.J.toLinearMap.baseChange A q)) :
    (Cube.action.relabel G.act g).SymmetricRing w
      (M.J.toLinearMap.baseChange A (taylorValue b q M.raw)) :=
  (M.origin b q hq hu hc.compatible ho).symmetric (M.raw_solved b q hq hu hc ho)
    hc hg (report_spatial b D _ ho G g) (M.raw_coordinates b q hq)

theorem raw_spin
    (ht : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w
      (M.J.toLinearMap.baseChange A q)) :
    (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w
      (M.J.toLinearMap.baseChange A (taylorValue b q M.raw)) :=
  (M.origin b q hq hu hc.compatible ho).symmetric (M.raw_solved b q hq hu hc ho)
    hc ht (report_spin b D _ ho) (M.raw_coordinates b q hq)

omit hc in
theorem raw_admissible (G : MenuAction Cube.action P.menu)
    (h : ∀ l : A →ₗ[ℝ] ℝ, Admissible G w a (coefficient l (M.J.toLinearMap.baseChange A q))) :
    ∀ l : A →ₗ[ℝ] ℝ, Admissible G w a
      (coefficient l (M.J.toLinearMap.baseChange A (taylorValue b q M.raw))) := by
  have he : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q) :=
    fun l => (h l).consistent
  intro l
  refine ⟨?_,M.raw_consistent b q hq hu he ho l,
    M.raw_spin b q hq hu he ho (fun c => (h c).spin) l,
    fun g => M.raw_spatial b q hq hu he ho G g (fun c => (h c).cube g) l⟩
  intro x hx
  have hz := M.raw_normalized b q hq x
  have hu' : Function.update x 0 a = x := by rw [←hx,Function.update_eq_self]
  rw [hu'] at hz
  rw [M.raw_coordinates b q hq,hz,map_zero]

end UniqueCFT.Report.Radial.JetChart
end
