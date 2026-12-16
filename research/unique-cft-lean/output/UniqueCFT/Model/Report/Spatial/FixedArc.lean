module

public import UniqueCFT.Model.Report.JetFixed
public import UniqueCFT.Model.Report.Spatial.Ring
public import UniqueCFT.Model.Report.Spatial.Restrict

/-! A fixed arc of the restricted germ is a fixed arc before
both projections. The full conditional law uses the corresponding
actual Taylor probabilities and no auxiliary chart law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Filter Null QFTModel.Ising3D Arc Spatial
open scoped TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀) (G : MenuAction Cube.action P.menu)
    (hm : M.x ∈ M.plane G) (hu : q₀ ∈ D.inputs) (ho : Odd n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] ↥(M.plane G))

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 750000

omit [FiniteDimensional ℝ A] in
theorem ambient_base (hz : coefficient b.residue.toLinearMap z = M.base G hm) :
    coefficient b.residue.toLinearMap ((M.plane G).subtype.baseChange A z) = M.x := by
  rw [coefficient_baseChange,hz]
  rfl

include hu ho in
theorem fixedArc (hz : coefficient b.residue.toLinearMap z = M.base G hm)
    (hf : taylorValue b z (M.restrict G) = z) :
    let q := (M.plane G).subtype.baseChange A z
    taylorValue b q M.R = q ∧ taylorValue b q M.raw = q ∧
      Posterior.CellLaw w a (M.embedArc q) (M.embedArc q) (report b D (M.embedArc q)) := by
  intro q
  have hr : taylorValue b q M.R = q := by
    refine include_fixed b z (M.plane G).subtypeL (g := M.R) ?_ ?_ ?_ hf
    · rw [hz]
      exact M.restrict_analytic G hm hu ho
    · rw [hz]
      exact M.analytic
    · rw [hz]
      exact M.restrict_eq G hm hu ho
  have hq := M.ambient_base G hm b z hz
  obtain ⟨hs,hc,_⟩ := M.admissible_ring G z
  exact ⟨hr,M.raw_fixed b q hq hu hc ho hs hr,M.cellLaw b q hq hu hc ho hs hr⟩

end UniqueCFT.Report.Radial.JetChart
end
