module

public import UniqueCFT.Lattice.Report.Arc.TaylorLeibniz

/-! The first derivative formula is valid between arbitrary finite
real algebras: the coefficient projection can lower the order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A B E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (c : Base B) (D : Differential A B) (q : A ⊗[ℝ] E) {f : E → ℝ}

theorem taylor_dot (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    D.dot (taylor b q f) = ∑ i, D.dot (Module.finBasis ℝ A i) *
      taylor c (D.project.toLinearMap.rTensor E q) (fun u => fderiv ℝ f u (directions q i)) := by
  let n := max b.order c.order
  have h₁ : b.order ≤ n+1 := (le_max_left _ _).trans (Nat.le_succ _)
  have h₂ : c.order ≤ n := le_max_right _ _
  rw [Jet.extend b q f h₁,Finset.sum_range_succ',map_add,Jet.zero,D.dot_real,add_zero,map_sum]
  simp only [Jet.dot b D q _ hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Jet.extend c _ _ h₂,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (_ * ·) (Jet.project b c D.project q k (Jet.analytic_diff q i hf))

def tangent (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    E →ₗ[ℝ] A := ∑ n ∈ Finset.range b.order, Jet.slot b q n hf

theorem tangent_apply (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (y : E) : tangent b q hf y = taylor b q (fun x => fderiv ℝ f x y) := by
  simp only [tangent,LinearMap.sum_apply,Jet.slot_apply,Jet.expansion]

theorem taylor_dot_apply (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    D.dot (taylor b q f) =
      ∑ i, Module.finBasis ℝ B i * taylor c (D.project.toLinearMap.rTensor E q)
        (fun u => fderiv ℝ f u (directions (D.dot.rTensor E q) i)) := by
  let Q := D.project.toLinearMap.rTensor E q
  have hf' : AnalyticAt ℝ f (coefficient c.residue.toLinearMap Q) := by
    unfold Q
    rwa [Jet.project_origin b q c D.project]
  let L := tangent c Q hf'
  have hl : L.liftBaseChange B (D.dot.rTensor E q) =
      ∑ i, Module.finBasis ℝ B i * L (directions (D.dot.rTensor E q) i) := by
    conv_lhs => rw [← reassemble (Module.finBasis ℝ B) (D.dot.rTensor E q)]
    simp only [map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul,directions]
  rw [taylor_dot b c D q hf]
  simpa only [L,tangent_apply] using (Jet.contract q L D.dot).symm.trans hl

end UniqueCFT.Report.Arc
end
