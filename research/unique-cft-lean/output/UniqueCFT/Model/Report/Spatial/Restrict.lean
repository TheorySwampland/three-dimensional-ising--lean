module

public import UniqueCFT.Model.Report.Spatial.Plane
public import UniqueCFT.Model.Report.JetOutput
public import UniqueCFT.Lattice.Report.Arc.Preserves

/-! Restriction to the closed space of normalized, coherent, and
symmetric directions. Finite real jets show that every output in a
strong neighborhood stays in the same space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open QFTModel.Ising3D Filter Set Spatial Null
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}
    (M : JetChart D B q₀) (G : MenuAction Cube.action P.menu)

theorem raw_preserves (hu : q₀ ∈ D.inputs) (ho : Odd n) :
    Arc.PreservesJets (M.plane G) M.raw M.x := by
  intro A _ _ _ b q hq h l
  have he := M.raw_admissible b q hq hu ho G (fun k => by
    rw [coefficient_baseChange,ContinuousLinearMap.coe_coe]
    exact sector_admissible (h k)) l
  rw [coefficient_baseChange,ContinuousLinearMap.coe_coe] at he
  exact he.mem

def base (hm : M.x ∈ M.plane G) : M.plane G := ⟨M.x,hm⟩

def restrict (y : M.plane G) : M.plane G :=
  if h : M.R y ∈ M.plane G then ⟨M.R y,h⟩ else 0

variable (hm : M.x ∈ M.plane G) (hu : q₀ ∈ D.inputs) (ho : Odd n)

include hu ho

theorem raw_eq :
    ∀ᶠ y : M.plane G in 𝓝 (M.base G hm), M.raw y = M.R y ∧ M.raw y ∈ M.plane G := by
  have ht : Tendsto (M.plane G).subtypeL (𝓝 (M.base G hm)) (𝓝 M.x) :=
    (M.plane G).subtypeL.continuous.tendsto _
  have hh := (M.raw_preserves G hu ho).eventually M.raw_analytic hm
  filter_upwards [ht.eventually hh] with y hy
  have he : M.raw y ∈ M.plane G := hy y.property
  refine ⟨?_,he⟩
  rw [M.formula,Function.comp_apply,Function.comp_apply,M.fixed_plane G]
  exact (M.fixed_plane G ⟨M.raw y,he⟩).symm

theorem restrict_eq :
    (M.plane G).subtypeL ∘ M.restrict G =ᶠ[𝓝 (M.base G hm)] M.R ∘ (M.plane G).subtypeL := by
  filter_upwards [M.raw_eq G hm hu ho] with y hy
  have he := hy.2
  rw [hy.1] at he
  simp only [Function.comp_apply,restrict,dite_eq_left he]
  rfl

theorem restrict_analytic : AnalyticAt ℝ (M.restrict G) (M.base G hm) := by
  have ha : AnalyticAt ℝ (M.R ∘ (M.plane G).subtypeL) (M.base G hm) :=
    M.analytic.comp ((M.plane G).subtypeL.analyticAt _)
  exact NormalFamily.analytic_subspace (ha.congr (M.restrict_eq G hm hu ho).symm)

theorem restrict_derivative (v : M.plane G) :
    (fderiv ℝ (M.restrict G) (M.base G hm) v : M.E) = fderiv ℝ M.R M.x v := by
  have h := (M.restrict_eq G hm hu ho).fderiv_eq (𝕜 := ℝ)
  have hd := M.restrict_analytic G hm hu ho
  rw [((M.plane G).subtypeL.hasFDerivAt.comp _ hd.differentiableAt.hasFDerivAt).fderiv,
    (M.analytic.differentiableAt.hasFDerivAt.comp (M.base G hm)
      (M.plane G).subtypeL.hasFDerivAt).fderiv] at h
  exact DFunLike.congr_fun h v

theorem restrict_compact :
    IsCompactOperator (fderiv ℝ (M.restrict G) (M.base G hm)) := by
  have hs : ∀ y : M.plane G, fderiv ℝ M.R M.x y ∈ M.plane G := by
    intro y
    rw [← M.restrict_derivative G hm hu ho y]
    exact Subtype.property _
  have he : (fderiv ℝ (M.restrict G) (M.base G hm) : M.plane G → M.plane G) =
      Set.codRestrict (fderiv ℝ M.R M.x ∘ (M.plane G).subtypeL) (M.plane G) hs :=
    funext fun v => Subtype.ext (M.restrict_derivative G hm hu ho v)
  rw [he]
  exact (M.derivative.comp_clm (M.plane G).subtypeL).codRestrict hs (M.plane_closed G)

theorem restrict_commute (v : M.plane G) :
    M.includePlane G (fderiv ℝ (M.restrict G) (M.base G hm) v) =
      D.evenDerivative q₀ (M.includePlane G v) := by
  change M.J (fderiv ℝ (M.restrict G) (M.base G hm) v) = _
  rw [M.restrict_derivative G hm hu ho v,M.commute]
  rfl

theorem restrict_agree :
    ∀ᶠ y in 𝓝 (M.base G hm), y ∈ M.part G → M.includePlane G y ∈ B.domain →
      M.restrict G y ∈ M.part G ∧
        M.includePlane G (M.restrict G y) = B.step (M.includePlane G y) := by
  have ht : Tendsto (M.plane G).subtypeL (𝓝 (M.base G hm)) (𝓝 M.x) :=
    (M.plane G).subtypeL.continuous.tendsto _
  filter_upwards [M.restrict_eq G hm hu ho,ht.eventually M.agree] with y he hy hs hd
  change (M.restrict G y : M.E) = M.R y at he
  change (M.restrict G y : M.E) ∈ M.K ∧ M.J (M.restrict G y) = _
  rw [he]
  exact hy hs hd

end UniqueCFT.Report.Radial.JetChart
end
