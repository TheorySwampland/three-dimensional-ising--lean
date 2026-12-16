module

public import UniqueCFT.Entropy.Transfer.Insertion
public import UniqueCFT.Entropy.MatrixTraceRestriction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bilinear insertions between two shell amplitudes

The sum of squared errors on each side uses the complete plane before
any of its distant coordinates are dropped.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Matrix Mutual
open scoped Matrix.Norms.L2Operator

variable {U M Z : Type*} [Fintype U] [Fintype M] [Fintype Z]

def squareMass (x : M → U → ℝ) := ∑ m, ∑ u, x m u ^ 2

theorem squareMass_nonneg (x : M → U → ℝ) : 0 ≤ squareMass x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def matrixPair (B : Matrix U U ℝ) (x y : M → U → ℝ) :=
  ∑ m, x m ⬝ᵥ B *ᵥ y m

variable (B : Matrix U U ℝ) {x y x' y' : M → U → ℝ}

theorem matrixPair_sub_left (x x' y : M → U → ℝ) :
    matrixPair B (x - x') y = matrixPair B x y - matrixPair B x' y := by
  simp only [matrixPair, Pi.sub_apply, sub_dotProduct, Finset.sum_sub_distrib]

theorem matrixPair_sub_right (x y y' : M → U → ℝ) :
    matrixPair B x (y - y') = matrixPair B x y - matrixPair B x y' := by
  simp only [matrixPair, Pi.sub_apply, mulVec_sub, dotProduct_sub, Finset.sum_sub_distrib]

theorem matrixPair_abs [DecidableEq U] (x y : M → U → ℝ) :
    |matrixPair B x y| ≤ ‖B‖ * Real.sqrt (squareMass x) * Real.sqrt (squareMass y) := by
  let a m := Real.sqrt (∑ u, x m u ^ 2)
  let b m := Real.sqrt (∑ u, y m u ^ 2)
  have he (m) : |x m ⬝ᵥ B *ᵥ y m| ≤ ‖B‖ * (a m * b m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp_rw [sq_abs]
    have hu := Real.sqrt_le_sqrt (sq_mulVec_le B (y m))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hu
    rw [mul_left_comm ‖B‖]
    exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => he m).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ a b).trans ?_)
    (norm_nonneg _)
  have ha (m) : a m ^ 2 = ∑ u, x m u ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb (m) : b m ^ 2 = ∑ u, y m u ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [ha, hb, squareMass, le_refl]

theorem matrixPair_error [DecidableEq U] (hx : squareMass x' ≤ 1)
    (hy : squareMass y ≤ 1) :
    |matrixPair B x y - matrixPair B x' y'| ≤
      ‖B‖ * (Real.sqrt (squareMass (x - x')) + Real.sqrt (squareMass (y - y'))) := by
  refine (abs_sub_le _ (matrixPair B x' y) _).trans ?_
  rw [← matrixPair_sub_left, ← matrixPair_sub_right, mul_add]
  have ha : Real.sqrt (squareMass x') ≤ 1 := Real.sqrt_le_one.mpr hx
  have hb : Real.sqrt (squareMass y) ≤ 1 := Real.sqrt_le_one.mpr hy
  exact add_le_add ((matrixPair_abs _ _ _).trans (mul_le_of_le_one_right (by positivity) hb))
    ((matrixPair_abs _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) ha) (Real.sqrt_nonneg _)))

def shellVector (a : M → Z → U → ℝ) (f : M → U → Z → ℝ) : M → U → ℝ :=
  fun m u => ∑ z, a m z u * f m u z

def planeVector (p : M → U → ℝ) (f : U → M → ℝ) : M → U → ℝ :=
  fun m u => Real.sqrt (p m u) * f u m

variable {a : M → Z → U → ℝ} {p : M → U → ℝ}
    (ha : ∀ m z u, 0 < a m z u)
    (hs : ∀ m u, ∑ z, a m z u = Real.sqrt (p m u))
    (hp : ∀ m u, 0 < p m u) (ht : ∑ m, ∑ u, p m u = 1)

omit [Fintype U] [Fintype M] in
include hs in
theorem shellVector_plane (f : U → M → ℝ) :
    shellVector a (fun m u _ => f u m) = planeVector p f := by
  funext m u
  rw [shellVector, ← Finset.sum_mul, hs, planeVector]

include hs ha hp ht in
theorem shellVector_bound {f : M → U → Z → ℝ} (hf : ∀ m u z, |f m u z| ≤ 1) :
    squareMass (shellVector a f) ≤ 1 := by
  rw [← ht]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun u _ => ?_
  have hb : |shellVector a f m u| ≤ Real.sqrt (p m u) := by
    rw [shellVector, ← hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_pos (ha _ _ _)]
    exact mul_le_of_le_one_right (ha _ _ _).le (hf _ _ _)
  simpa only [sq_abs, Real.sq_sqrt (hp m u).le] using pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem squareMass_shell (a : M → Z → U → ℝ) (f : M → U → Z → ℝ) :
    squareMass (shellVector a f) =
      ∑ m, ∑ z, ∑ t, ∑ u, a m z u * a m t u * (f m u z * f m u t) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs =>
    arg 2
    ext u
    rw [shellVector, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

include hs in
theorem squareMass_difference (f : Z → ℝ) (g : U → M → ℝ) :
    squareMass (shellVector a (fun _ _ => f) - planeVector p g) =
      ∑ m, ∑ z, ∑ t, ∑ u, a m z u * a m t u * ((f z - g u m) * (f t - g u m)) := by
  have he : shellVector a (fun _ _ => f) - planeVector p g =
      shellVector a (fun m u z => f z - g u m) := by
    rw [← shellVector_plane hs g]
    funext m u
    simp only [shellVector, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [he, squareMass_shell]

end UniqueCFT.Entropy.Transfer
end
