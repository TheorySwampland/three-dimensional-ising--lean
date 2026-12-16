module

public import UniqueCFT.Model.Report.Spatial.Restrict
public import UniqueCFT.Model.Report.Spatial.Ring
public import UniqueCFT.Lattice.Report.Arc.TaylorNatural

/-! The restricted chart and the original chart have intertwining
finite-algebra derivatives. The residue determines the neighborhood
on which the strong chart identities are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Spatial Arc
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀) (G : MenuAction Cube.action P.menu)
    (hm : M.x ∈ M.plane G) (hu : q₀ ∈ D.inputs) (ho : Odd n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] ↥(M.plane G)) (hz : coefficient b.residue.toLinearMap z = M.base G hm)

include hu ho hz

theorem taylor_restrict :
    (taylorMap b ((M.plane G).subtype.baseChange A z) M.R).comp ((M.plane G).subtype.baseChange A) =
      ((M.plane G).subtype.baseChange A).comp (taylorMap b z (M.restrict G)) := by
  apply LinearMap.ext
  intro v
  refine (taylorMap_intertwine b z (M.plane G).subtypeL
    (f := M.restrict G) (g := M.R) ?_ ?_ ?_ v).symm
  · rw [hz]
    exact M.restrict_analytic G hm hu ho
  · rw [hz]
    exact M.analytic
  rw [hz]
  exact M.restrict_eq G hm hu ho

theorem taylor_restrict_apply (v : A ⊗[ℝ] ↥(M.plane G)) :
    taylorMap b ((M.plane G).subtype.baseChange A z) M.R
        ((M.plane G).subtype.baseChange A v) =
      (M.plane G).subtype.baseChange A (taylorMap b z (M.restrict G) v) :=
  DFunLike.congr_fun (M.taylor_restrict G hm hu ho b z hz) v

end UniqueCFT.Report.Radial.JetChart
end
