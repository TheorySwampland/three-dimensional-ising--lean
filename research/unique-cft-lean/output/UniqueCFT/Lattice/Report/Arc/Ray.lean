module

public import UniqueCFT.Lattice.Report.Arc.TaylorSlot
public import UniqueCFT.Lattice.Report.Arc.JetDifferential
public import UniqueCFT.Lattice.Report.Arc.TaylorValue
import Mathlib.Tactic.FieldSimp

/-! A single infinitesimal direction recovers the diagonal Taylor
series independently of the basis chosen for the coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (t : A) (x v : E)

def ray : A ⊗[ℝ] E := (1:A) ⊗ₜ[ℝ] x + t ⊗ₜ[ℝ] v

omit [FiniteDimensional ℝ A] in
theorem ray_base (ht : b.residue t = 0) : coefficient b.residue.toLinearMap (ray t x v) = x := by
  simp only [ray,map_add,coefficient_tmul,AlgHom.toLinearMap_apply,map_one,ht,one_smul,
    zero_smul,add_zero]

namespace Jet

variable {f : E → ℝ}

theorem ray_step (ht : b.residue t = 0) (hf : AnalyticAt ℝ f x) (n : ℕ) :
    ((n:ℝ)+1) • coeff b (ray t x v) f (n+1) =
    t * coeff b (ray t x v) (fun y => fderiv ℝ f y v) n := by
  have hf' : AnalyticAt ℝ f (coefficient b.residue.toLinearMap (ray t x v)) := by
    rwa [ray_base b t x v ht]
  have he := increment b (ray t x v)
  rw [ray_base b t x v ht,ray,add_sub_cancel_left] at he
  have h := congrArg ((slot b (ray t x v) n hf').liftBaseChange A) he
  rw [step b _ _ hf']
  simp only [map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul,slot_apply] at h
  exact h

theorem ray_coeff (ht : b.residue t = 0) (hf : AnalyticAt ℝ f x) (n : ℕ) :
    coeff b (ray t x v) f n =
      (iteratedFDeriv ℝ n f x (fun _ => v)/(n.factorial:ℝ)) • t^n := by
  induction n generalizing f with
  | zero =>
    rw [zero,ray_base b t x v ht,iteratedFDeriv_zero_apply,Nat.factorial_zero,Nat.cast_one,
      div_one,pow_zero,Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have hv := analytic_slot v hf
    let L := ContinuousLinearMap.apply ℝ ℝ v
    have he : iteratedFDeriv ℝ (n+1) f x (fun _ => v) =
        iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x (fun _ => v) := by
      change _ = iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x _
      rw [iteratedFDeriv_succ_apply_right,
        L.iteratedFDeriv_comp_left (show ContDiffAt ℝ n _ _ from hf.fderiv.contDiffAt)
          (i := n) le_rfl]
      rfl
    apply smul_right_injective A (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [ray_step b t x v ht hf,ih hv,mul_smul_comm,← pow_succ',smul_smul,he,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    congr 1
    field_simp

end Jet

end UniqueCFT.Report.Arc
end
