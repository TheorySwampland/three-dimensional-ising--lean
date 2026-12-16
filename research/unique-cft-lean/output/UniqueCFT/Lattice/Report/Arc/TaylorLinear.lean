module

public import UniqueCFT.Lattice.Report.Arc.TaylorStep

/-! Evaluation of a continuous linear form has exactly its scalar
part and infinitesimal part, including in order-one algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_readout (q : A ⊗[ℝ] E) (F : E →L[ℝ] ℝ) (l : A →ₗ[ℝ] ℝ) :
    l (TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q)) = F (coefficient l q) := by
  induction q using TensorProduct.inductionOn with
  | tmul c s => simp [mul_comm]
  | add q r hq hr => simp only [map_add,hq,hr]

variable [FiniteDimensional ℝ A] (B : Base A) (q : A ⊗[ℝ] E)

namespace Jet

theorem linear_sum (F : E →L[ℝ] ℝ) :
    (∑ i, F (directions q i) • infinitesimal B i) =
      TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q) -
        algebraMap ℝ A (F (coefficient B.residue.toLinearMap q)) := by
  let t := TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q)
  let b := Module.finBasis ℝ A
  have h : (∑ i, F (directions q i) • b i) = t := by
    have he (i) : F (directions q i) = b.repr t i := (linear_readout q F (b.coord i)).symm
    simp only [he,b.sum_repr]
  have he := congrArg (fun z => algebraMap ℝ A (B.residue z)) h
  simp only [map_sum,map_smul,smul_eq_mul,map_mul] at he
  have hr : B.residue t = F (coefficient B.residue.toLinearMap q) :=
    linear_readout q F B.residue.toLinearMap
  rw [hr] at he
  simp only [infinitesimal,smul_sub,Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) h ?_
  simpa only [Algebra.smul_def] using he

theorem diff_linear (i : Slots A) (F : E →L[ℝ] ℝ) :
    diff q i F = fun _ => F (directions q i) := by
  funext x
  rw [diff,F.hasFDerivAt.fderiv]

theorem linear_one (F : E →L[ℝ] ℝ) :
    coeff B q F 1 =
      TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q) -
        algebraMap ℝ A (F (coefficient B.residue.toLinearMap q)) := by
  have hs := step B q 0 (F.analyticAt _)
  rw [Nat.cast_zero,zero_add,one_smul] at hs
  rw [← linear_sum,hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff_linear,zero,Algebra.smul_def,mul_comm]

theorem linear_higher (F : E →L[ℝ] ℝ) (n : ℕ) : coeff B q F (n+1+1) = 0 := by
  have hs := step B q (n+1) (F.analyticAt _)
  have hc (i) : coeff B q (diff q i F) (n+1) = 0 := by
    rw [diff_linear,coeff,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    simp
  simp only [hc,mul_zero,Finset.sum_const_zero] at hs
  exact (smul_right_injective A (show ((n+1:ℕ):ℝ)+1 ≠ 0 by positivity))
    (hs.trans (smul_zero _).symm)

end Jet

theorem taylor_ev (F : E →L[ℝ] ℝ) :
    taylor B q F = TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q) := by
  have he := Jet.mem B q F B.order
  rw [Base.ideal,B.nil,Ideal.mem_bot] at he
  have hs : (∑ n ∈ Finset.range (B.order+1), Jet.coeff B q F n) = taylor B q F := by
    rw [Finset.sum_range_succ,he,add_zero,Jet.expansion]
  rw [← hs,Finset.sum_range_succ',Jet.zero]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Resampling.positive_order B).ne'
  rw [hk,Finset.sum_range_succ',Jet.linear_one]
  simp only [Jet.linear_higher,Finset.sum_const_zero,zero_add,sub_add_cancel]

end UniqueCFT.Report.Arc
end
