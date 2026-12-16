module

public import UniqueCFT.Lattice.Report.Arc.TaylorProject
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! Differentiating one homogeneous Taylor coefficient amounts to
marking one of its basis slots. The induction exchanges the two
outermost slots by the symmetry of the second derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null Filter
open scoped TensorProduct Classical Topology

variable {A B E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (D : Differential A B) (q : A ⊗[ℝ] E) {f : E → ℝ}

theorem exchange {x : E} (hf : AnalyticAt ℝ f x) (i j : Slots A) :
    diff q j (diff q i f) =ᶠ[𝓝 x] diff q i (diff q j f) := by
  filter_upwards [hf.eventually_analyticAt] with u hu
  have hd := hu.fderiv.differentiableAt
  unfold diff
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]
  exact hu.contDiffAt.isSymmSndFDerivAt_of_omega _ _

theorem dot_increment (i : Slots A) :
    D.dot (infinitesimal b i) = D.dot (Module.finBasis ℝ A i) := by
  rw [infinitesimal,map_sub,D.dot_real,sub_zero]

theorem marked (n : ℕ) (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    (∑ i, D.project (infinitesimal b i) *
      ∑ j, D.dot (Module.finBasis ℝ A j) *
        D.project (coeff b q (diff q j (diff q i f)) n)) =
    ((n:ℝ)+1) • ∑ i, D.dot (Module.finBasis ℝ A i) *
      D.project (coeff b q (diff q i f) (n+1)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_smul_comm,← map_smul,step b q n (analytic_diff q i hf),map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,congr b q n (exchange q hf j i),mul_left_comm]

theorem dot (n : ℕ) (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    D.dot (coeff b q f (n+1)) = ∑ i, D.dot (Module.finBasis ℝ A i) *
      D.project (coeff b q (diff q i f) n) := by
  induction n generalizing f with
  | zero =>
    have h := step b q 0 hf
    rw [Nat.cast_zero,zero_add,one_smul] at h
    rw [h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.leibniz,dot_increment,zero,D.dot_real,mul_zero,add_zero]
  | succ n ih =>
    have he := congrArg D.dot (step b q (n+1) hf)
    rw [map_smul,map_sum] at he
    have hd i := ih (analytic_diff q i hf)
    simp only [D.leibniz,dot_increment,hd,Finset.sum_add_distrib] at he
    rw [marked b D q n hf] at he
    apply smul_right_injective B (show ((n+1:ℕ):ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [he,Nat.cast_add,Nat.cast_one,add_smul ((n:ℝ)+1) 1,one_smul,add_comm]

end UniqueCFT.Report.Arc.Jet
end
