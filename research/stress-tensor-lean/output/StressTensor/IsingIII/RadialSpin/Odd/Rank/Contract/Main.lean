module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Cons
import StressTensor.Primary.Frame.Rotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Permuting slots, contracting a pair of slots and applying a linear
reading commute with simultaneous rotation of the polarizations. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial

variable {n : ℕ} {E B : Type*}

theorem rotate_map [AddCommMonoid E] [Module ℝ E] [AddCommMonoid B] [Module ℝ B]
    (F : E →ₗ[ℝ] B) (i j : Fin 3) (t : ℝ) (Q : Index n → E) (v : Index n) :
    F (rotate i j t Q v) = rotate i j t (fun w => F (Q w)) v := by
  simp only [rotate, map_sum, map_smul]

theorem rotate_permute [AddCommMonoid E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (Q : Index n → E) (σ : Equiv.Perm (Fin n)) (v : Index n) :
    rotate i j t (fun w => Q (w ∘ σ)) v = rotate i j t Q (v ∘ σ) := by
  let e : Equiv.Perm (Index n) :=
    ⟨fun w => w ∘ σ, fun w => w ∘ σ.symm, fun w => by funext k; simp,
      fun w => by funext k; simp⟩
  unfold rotate
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp e _)
  intro w _
  exact congrArg (fun c : ℝ => c • Q (w ∘ σ))
    (Equiv.prod_comp σ (fun k => planeTurn i j t (axis (v k)) (w k))).symm

theorem rotate_skew [AddCommGroup E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (L : Index (n+2) → E) : rotate i j t (skew L) = skew (rotate i j t L) := by
  funext v
  rw [skew, ← rotate_permute]
  simp only [rotate, skew, smul_sub, Finset.sum_sub_distrib]

/-- Completeness of the three rotated axes, in Cartesian coordinates. -/
theorem plane_rows (i j : Fin 3) (t : ℝ) (b c : Fin 3) :
    (∑ a : Fin 3, planeTurn i j t (axis a) b * planeTurn i j t (axis a) c) =
      if b = c then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M b c)
    (mul_eq_one_symm (Primary.Frame.rotation_orthogonal i j t))
  simp only [← Primary.Frame.rotation_apply, axis, Matrix.mulVec_single_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  exact h

theorem rotate_traceHead [AddCommMonoid E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (L : Index (n+2) → E) : rotate i j t (traceHead L) = traceHead (rotate i j t L) := by
  funext v
  have hleft : rotate i j t (traceHead L) v =
      ∑ b : Fin 3, rotate i j t (fun w => L (Fin.cons b (Fin.cons b w))) v := by
    simp only [rotate, traceHead, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hleft, traceHead]
  simp only [rotate_cons, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, plane_rows]
  simp [ite_smul]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
