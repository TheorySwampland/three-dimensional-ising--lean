module

public import StressTensor.Conservation.Inversion.Covariance
public import StressTensor.Conservation.Isolate.Translate
import Mathlib.Data.Matrix.Basis

/-! Fix all stress polarizations except the first one. The resulting
matrix of mixed kernels obeys the componentwise transformation law used
in the polynomial Kelvin calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {k m : ℕ} {x : Point 2} {p : Config 2 k} {q : Config 2 m}

def component (K : MixedKernel) (p : Config 2 k) (q : Config 2 m) (A : Fin k → Tensor) :
    Components :=
  fun d b u => K (k+1) m (Fin.cons u p) q (Fin.cons (Matrix.single d b 1) A)

theorem component_symm (ht : IsSymmetricTraceless K) (h : IsSeparated (Fin.cons x p) q)
    (A : Fin k → Tensor) (i j : Fin 3) :
    component K p q A i j x = component K p q A j i x := by
  have he := (ht (k+1) m _ _ h (Fin.cons (Matrix.single i j 1) A) 0).1
  rw [Fin.cons_zero, Matrix.transpose_single, Fin.update_cons_zero] at he
  exact he.symm

def first (K : MixedKernel) (x : Point 2) (p : Config 2 k) (q : Config 2 m)
    (A : Fin k → Tensor) : Tensor →ₗ[ℝ] ℝ :=
  (K (k+1) m (Fin.cons x p) q).toLinearMap (Fin.cons 0 A) 0

theorem first_apply (A : Fin k → Tensor) (B : Tensor) :
    first K x p q A B = K (k+1) m (Fin.cons x p) q (Fin.cons B A) := by
  rw [first, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]

theorem component_trace (ht : IsSymmetricTraceless K) (h : IsSeparated (Fin.cons x p) q)
    (A : Fin k → Tensor) : (∑ i, component K p q A i i x) = 0 := by
  have he := (ht (k+1) m _ _ h (Fin.cons 0 A) 0).2
  rw [Fin.update_cons_zero, ← first_apply, ← Matrix.sum_single_one, map_sum] at he
  simpa only [first_apply, component] using he

theorem first_expansion (A : Fin k → Tensor) (B : Tensor) :
    first K x p q A B = ∑ i, ∑ j, B i j * component K p q A i j x := by
  conv => lhs; rw [Matrix.matrix_eq_sum_single B]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (B i j) = B i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, first_apply]
  rfl

private theorem transformed_entry (Q : Tensor) (d b i j : Fin 3) :
    transform Q (Matrix.single d b 1) i j = Q i d * Q j b := by
  rw [transform, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Matrix.vecMulVec_apply]
  rfl

theorem pullback_as_first (hx : x ≠ 0) (A : Fin k → Tensor) (d b : Fin 3) :
    pullback (component K p q A) d b x =
      sqLength x ^ 2 * first K (Kelvin.inv x) p q A
        (transform (inversionMatrix x) (Matrix.single d b 1)) := by
  rw [first_expansion]
  unfold pullback contraction
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [frame_eq x hx, frame_eq x hx, transformed_entry]
  ring

def tailWeight (Δ : ℝ) (p : Config 2 k) (q : Config 2 m) : ℝ :=
  (∏ i, radius (p i) ^ 6) * ∏ j, radius (q j) ^ (2 * Δ)

theorem tail_weight_ne (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0) (Δ : ℝ) :
    tailWeight Δ p q ≠ 0 :=
  (mul_pos (Finset.prod_pos (fun i _ => pow_pos (radius_pos_of_ne _ (hp i)) 6))
    (Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (radius_pos_of_ne _ (hq j)) (2 * Δ)))).ne'

def inverseComponent (K : MixedKernel) (p : Config 2 k) (q : Config 2 m)
    (A : Fin k → Tensor) : Components :=
  component K (fun i => Kelvin.inv (p i)) (fun j => Kelvin.inv (q j))
    (fun i => transform (inversionMatrix (p i)) (A i))

theorem pullback_eq (hP : IsPrimary Δ K) (h : IsSeparated (Fin.cons x p) q)
    (hx : x ≠ 0) (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0)
    (A : Fin k → Tensor) (d b : Fin 3) :
    pullback (inverseComponent K p q A) d b x =
      tailWeight Δ p q * sqLength x ^ 5 * component K p q A d b x := by
  let B : Tensor := Matrix.single d b 1
  have hx' : ∀ i, (Fin.cons x p : Config 2 (k+1)) i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hp i
  have he := (hP (k+1) m _ _ h (Fin.cons B A)).2 hx' hq
  have hpos : (fun i => Kelvin.inv ((Fin.cons x p : Config 2 (k+1)) i)) =
      Fin.cons (Kelvin.inv x) (fun i => Kelvin.inv (p i)) := by
    funext i
    cases i using Fin.cases <;> simp
  have hpol : (fun i => transform (inversionMatrix ((Fin.cons x p : Config 2 (k+1)) i))
      ((Fin.cons B A : Fin (k+1) → Tensor) i)) =
      Fin.cons (transform (inversionMatrix x) B)
        (fun i => transform (inversionMatrix (p i)) (A i)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [Fin.prod_univ_succ] at he
  simp only [Fin.cons_zero, Fin.cons_succ, hpol] at he
  unfold inverseComponent
  rw [pullback_as_first hx, first_apply]
  rw [← hpos, show Matrix.single d b 1 = B from rfl]
  unfold Kelvin.inv
  rw [he, tailWeight, component, ← radius_sq]
  unfold B
  ring

end StressTensor.Conservation.Inversion
end
