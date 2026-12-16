module

public import UniqueCFT.Lattice.Report.Arc.ReportDot
public import UniqueCFT.Lattice.Report.Arc.Wide.Ratio
public import UniqueCFT.Lattice.Report.Null.TensorRapid

/-! Expand a coefficient differential in real tangent directions. The
differentiated report score, including the gain, then reconstructs the
same insertion as the true finite-algebra derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open Radial (Weight Space Step)
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

section

variable {Y : Type} [Fintype Y] {a : Y} {w : Weight} {V : Local B Y}
    {q : B ⊗[ℝ] Space Y}

theorem Ratio.smul (h : Ratio w a V q) (c : B) : Ratio w a (c • V) (c • q) := by
  intro l x
  rw [coefficient_smul,coefficient_smul]
  exact h _ x

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
theorem Ratio.sum {ι : Type} [Fintype ι] {v : ι → Local B Y} {u : ι → B ⊗[ℝ] Space Y}
    (hv : ∀ i, Ratio w a (v i) (u i)) : Ratio w a (∑ i, v i) (∑ i, u i) := by
  intro l x
  rw [map_sum,map_sum,map_sum]
  refine (hasSum_sum (s := Finset.univ) (fun i _ => hv i l x)).congr_fun fun i => ?_
  simp only [Projection.change,Submodule.coe_sum,Finset.sum_apply,Finset.sum_sub_distrib]

omit [Fintype Y] in
theorem spinAverage_sum {ι : Type} [Fintype ι] (φ : Y → Y) (c : ι → B) (v : ι → Local B Y) :
    spinAverage φ (∑ i, c i • v i) = ∑ i, c i • spinAverage φ (v i) := by
  simp only [spinAverage,map_sum,map_smul,smul_add,Finset.smul_sum,Finset.sum_add_distrib,
    smul_comm (1/2:ℝ)]

end

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
theorem dot_decompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Differential A B) (q : A ⊗[ℝ] E) :
    H.dot.rTensor E q = ∑ i, H.dot (Module.finBasis ℝ A i) • (1 ⊗ₜ[ℝ] directions q i) := by
  conv_lhs => rw [← reassemble (Module.finBasis ℝ A) q]
  simp only [map_sum,LinearMap.rTensor_tmul,smul_tmul',smul_eq_mul,mul_one,directions]

namespace Wide

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} (b : Base A) (c : Base B) (H : Differential A B)
    (D : Step P n w a) (q : A ⊗[ℝ] Space P.menu.A)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem score_dot (i : Site) (y : P.menu.A) :
    H.fineScore c (report b D q) i y =
      ∑ j, H.dot (Module.finBasis ℝ A j) •
        scoreCylinder (reportDerivative c D (H.project.toLinearMap.rTensor _ q)
          (directions q j)) i y := by
  apply eval_ext
  intro x
  simp only [Differential.eval_fineScore,map_sum,map_smul,eval_scoreCylinder,
    smul_eq_mul,report_logScore b c,reportDerivative]

theorem insertion_dot :
    let t := H.project.toLinearMap.rTensor _ q
    let R := Posterior.reverse w a t (report c D t)
    H.insertion c (report b D q) R 0 (unit B P.menu.A) =
      ∑ j, H.dot (Module.finBasis ℝ A j) • insertion c D t (directions q j) := by
  intro t R
  apply eval_ext
  intro x
  simp only [Differential.eval_insertion,score_dot b c,map_sum,map_smul,
    insertion,eval_scoreInsertion]
  rfl

theorem pushed_dot :
    let t := H.project.toLinearMap.rTensor _ q
    let R := Posterior.reverse w a t (report c D t)
    transported n R ((root w a).baseChange B (H.dot.rTensor _ q))
      (H.insertion c (report b D q) R 0 (unit B P.menu.A)) =
      ∑ j, H.dot (Module.finBasis ℝ A j) • pushed c D t (directions q j) := by
  intro t R
  rw [insertion_dot b c H D q,transported,dot_decompose]
  simp only [pushed,transported,map_sum,map_smul,LinearMap.baseChange_tmul,
    smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  refine congrArg (· + _) ?_
  exact Finset.sum_comm

end Wide
end UniqueCFT.Report.Arc
end
