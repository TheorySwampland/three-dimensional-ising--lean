module

public import UniqueCFT.Lattice.Report.Arc.Differential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Taylor evaluation on a nilpotent perturbation of a real point.
Every positive term is built from the augmentation ideal. Finite
normalizations of analytic probability rows are preserved exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)

abbrev Slots (A : Type) [CommRing A] [Algebra ℝ A] := Fin (Module.finrank ℝ A)

def infinitesimal (i : Slots A) : A :=
  Module.finBasis ℝ A i - algebraMap ℝ A (B.residue (Module.finBasis ℝ A i))

def directions (i : Slots A) := coefficient ((Module.finBasis ℝ A).coord i) q

def term (f : E → ℝ) (j : ℕ) : A :=
  ∑ r : Fin (j+1) → Slots A,
    (iteratedFDeriv ℝ (j+1) f (coefficient B.residue.toLinearMap q)
      (fun k => directions q (r k)) / ((j+1).factorial:ℝ)) •
        ∏ k, infinitesimal B (r k)

def taylor (f : E → ℝ) : A :=
  algebraMap ℝ A (f (coefficient B.residue.toLinearMap q)) +
    ∑ j ∈ Finset.range (B.order-1), term B q f j

@[simp] theorem residue_infinitesimal (i : Slots A) : B.residue (infinitesimal B i) = 0 := by
  rw [infinitesimal,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]

@[simp] theorem residue_term (f : E → ℝ) (j : ℕ) : B.residue (term B q f j) = 0 := by
  rw [term,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_smul,map_prod,Finset.prod_eq_zero (Finset.mem_univ (0:Fin (j+1)))
    (residue_infinitesimal B _),smul_zero]

theorem residue_taylor (f : E → ℝ) :
    B.residue (taylor B q f) = f (coefficient B.residue.toLinearMap q) := by
  simp only [taylor,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,map_sum,
    residue_term,Finset.sum_const_zero,add_zero]

theorem taylor_const (c : ℝ) : taylor B q (fun _ => c) = algebraMap ℝ A c := by
  have ht (j : ℕ) : term B q (fun _ => c) j = 0 := by
    rw [term,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp
  simp only [taylor,ht,Finset.sum_const_zero,add_zero]

theorem taylor_sum {ι : Type} [Fintype ι] (f : ι → E → ℝ)
    (hf : ∀ i, AnalyticAt ℝ (f i) (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => ∑ i, f i x) = ∑ i, taylor B q (f i) := by
  have ht (j : ℕ) : term B q (fun x => ∑ i, f i x) j = ∑ i, term B q (f i) j := by
    unfold term
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hf i).contDiffAt)]
    conv_rhs => rw [Finset.sum_comm]
    simp only [sum_apply,Finset.sum_div,Finset.sum_smul]
  simp only [taylor,map_sum,ht,Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end UniqueCFT.Report.Arc
end
