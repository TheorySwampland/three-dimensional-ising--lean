module

public import UniqueCFT.Lattice.Report.Arc.ProjectLimit
public import UniqueCFT.Lattice.Report.Arc.WordLaw
public import UniqueCFT.Lattice.Report.Arc.ReportDot

/-! Projecting an arc preserves the posterior word law. There is no
second stationarity assumption on the coefficient ring used after
differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace Posterior

open Filter
open scoped Topology

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem project_odds (c : Base B) (π : A →ₐ[ℝ] B) (T : Reading b n Y)
    (i : Site) (x z : Y) (y : Site → Y) :
    π (odds T i x z y) = odds (T.project c π) i x z y := by
  have hi := project_inverse π (inverse_mul b (T.positive (observed i y) x))
    (inverse_mul c ((T.project c π).positive (observed i y) x)) rfl
  rw [odds,odds,map_mul,hi]
  rfl

theorem project_ratio (c : Base B) (π : A →ₐ[ℝ] B) (T : Reading b n Y)
    (k : ℕ) (x : Site → Y) (v : Resampling.Word Y k) :
    π.toLinearMap.rTensor _ (ratio T k x v) = ratio (T.project c π) k x v := by
  apply eval_ext
  intro y
  simp only [Differential.eval_tensor,eval_ratio,wordOdds,AlgHom.toLinearMap_apply,map_prod,
    project_odds c π]

theorem WordLaw.project {r : A ⊗[ℝ] Space Y} (hw : WordLaw w a q r T)
    (h : Solved w a q T) (c : Base B) (π : A →ₐ[ℝ] B) :
    WordLaw w a (π.toLinearMap.rTensor _ q) (π.toLinearMap.rTensor _ r) (T.project c π) := by
  intro k x v
  have he := congrArg π (hw k x v)
  have hr := congrArg (eval x) (h.project_reverse c π (ratio T k x v))
  rw [Differential.eval_tensor,project_ratio,AlgHom.toLinearMap_apply] at hr
  rw [map_mul,mass_project b c π,mass_project b c π,hr] at he
  exact he

theorem WordLaw.report {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {a : P.menu.A} {S : Step P n w a} {v : A ⊗[ℝ] Space P.menu.A}
    (hw : WordLaw w a v v (Arc.report b S v)) (h : Solved w a v (Arc.report b S v))
    (c : Base B) (π : A →ₐ[ℝ] B) :
    let u := π.toLinearMap.rTensor _ v
    WordLaw w a u u (Arc.report c S u) := by
  simpa only [report_project_eq] using hw.project h c π

end Posterior

end UniqueCFT.Report.Arc
end
