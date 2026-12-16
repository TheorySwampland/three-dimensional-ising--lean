module

public import UniqueCFT.Lattice.Report.Arc.TaylorSlot
public import UniqueCFT.Lattice.Report.Arc.Jet
import Mathlib.Tactic.FieldSimp

/-! Expanding the Taylor coefficient in any fixed finite tensor
decomposition of the increment. The dictionary between word sums
and homogeneous derivatives does not depend on a basis of the ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null
open scoped TensorProduct Classical

variable {A E σ : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype σ]
    (u : σ → A) (v : σ → E) {f : E → ℝ}

def word (f : E → ℝ) (n : ℕ) :=
  ∑ r : Fin n → σ,
    (iteratedFDeriv ℝ n f 0 (fun k => v (r k)) / (n.factorial:ℝ)) • ∏ k, u (r k)

omit [Fintype σ] in
theorem word_deriv (hf : AnalyticAt ℝ f 0) (n : ℕ) (i : σ) (r : Fin n → σ) :
    iteratedFDeriv ℝ (n+1) f 0 (fun k => v (Fin.snoc (α := fun _ => σ) r i k)) =
    iteratedFDeriv ℝ n (fun x => fderiv ℝ f x (v i)) 0 (fun k => v (r k)) := by
  have he : (fun k => v (Fin.snoc (α := fun _ => σ) r i k)) =
      Fin.snoc (α := fun _ => E) (fun k => v (r k)) (v i) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.snoc_last,Fin.snoc_last]
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
  rw [he]
  exact (jet_derivative hf (ContinuousLinearMap.id ℝ ℝ) (v i) n (fun k => v (r k))).symm

theorem word_step (n : ℕ) (hf : AnalyticAt ℝ f 0) :
    ((n:ℝ)+1) • word u v f (n+1) =
      ∑ i, u i * word u v (fun x => fderiv ℝ f x (v i)) n := by
  let e := Fin.snocEquiv (n := n) (fun _ => σ)
  rw [word,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [word,Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [e,Fin.snocEquiv_apply,word_deriv v hf,Fin.prod_univ_castSucc,
    Fin.snoc_castSucc,Fin.snoc_last,smul_smul,mul_smul_comm]
  rw [mul_comm (u i)]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

variable [FiniteDimensional ℝ A] (b : Base A) (q : A ⊗[ℝ] E)

theorem slot_sum (L : E →ₗ[ℝ] A) (h0 : coefficient b.residue.toLinearMap q = 0)
    (he : q = ∑ i, u i ⊗ₜ[ℝ] v i) :
    (∑ i, infinitesimal b i * L (directions q i)) = ∑ i, u i * L (v i) := by
  have hm := increment b q
  rw [h0,TensorProduct.tmul_zero,sub_zero] at hm
  have h := congrArg (L.liftBaseChange A) (hm.trans he)
  simpa only [map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul] using h

theorem coeff_word (h0 : coefficient b.residue.toLinearMap q = 0)
    (he : q = ∑ i, u i ⊗ₜ[ℝ] v i) (n : ℕ) (hf : AnalyticAt ℝ f 0) :
    coeff b q f n = word u v f n := by
  induction n generalizing f with
  | zero => simp [zero,h0,word,iteratedFDeriv_zero_apply,Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have ha : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q) := h0.symm ▸ hf
    apply smul_right_injective A (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [step b q n ha,word_step u v n hf]
    refine (slot_sum u v b q (slot b q n ha) h0 he).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (ih (analytic_slot (v i) hf))

theorem taylor_word (h0 : coefficient b.residue.toLinearMap q = 0)
    (he : q = ∑ i, u i ⊗ₜ[ℝ] v i) (hf : AnalyticAt ℝ f 0) :
    taylor b q f = ∑ n ∈ Finset.range b.order, ∑ r : Fin n → σ,
      algebraMap ℝ A (iteratedFDeriv ℝ n f 0 (fun k => v (r k)) / (n.factorial:ℝ)) *
        ∏ k, u (r k) := by
  simp only [expansion,coeff_word u v b q h0 he _ hf,word,Algebra.smul_def]

end UniqueCFT.Report.Arc.Jet
end
