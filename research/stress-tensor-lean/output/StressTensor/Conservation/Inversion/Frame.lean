module

public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Polynomial frame for the Kelvin inversion. Multiplying the orthogonal
part by the squared radius avoids differentiating any denominators. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

def frame (x : Point 2) (i j : Fin 3) : ℝ :=
  sqLength x * delta i j - 2 * x i * x j

def basis (i : Fin 3) : Point 2 := Pi.single i 1

def row (x : Point 2) (i : Fin 3) : Point 2 := fun d => frame x i d

def slope (x : Point 2) (d : Fin 3) (f : Point 2 → ℝ) : ℝ :=
  fderiv ℝ f x (basis d)

def frameGradient (x : Point 2) (i j d : Fin 3) : ℝ :=
  2 * x d * delta i j - 2 * (delta d i * x j + x i * delta d j)

theorem basis_apply (i j : Fin 3) : basis i j = delta i j := by
  simp [basis, delta, Pi.single_apply, eq_comm]

theorem row_eq (x : Point 2) (i : Fin 3) :
    row x i = sqLength x • basis i - (2 * x i) • x := by
  funext d
  simp only [row, frame, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basis_apply]

theorem row_radial (x : Point 2) (i : Fin 3) :
    x ⬝ᵥ row x i = -sqLength x * x i := by
  rw [row_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul, basis, dotProduct_single,
    smul_eq_mul, smul_eq_mul, mul_one]
  unfold sqLength
  ring

theorem sum_radial (x : Point 2) (i : Fin 3) :
    (∑ d, x d * frame x i d) = -sqLength x * x i :=
  row_radial x i

theorem frame_eq (x : Point 2) (hx : x ≠ 0) (i j : Fin 3) :
    frame x i j = sqLength x * inversionMatrix x i j := by
  have h := sqLength_pos hx
  simp only [frame, inversionMatrix, radius_sq, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, delta]
  field_simp

theorem differentiable_sq (x : Point 2) : DifferentiableAt ℝ sqLength x := by
  unfold sqLength dotProduct
  fun_prop

theorem derivative_sq (x v : Point 2) : fderiv ℝ sqLength x v = 2 * (x ⬝ᵥ v) := by
  have he (j : Fin 3) : DifferentiableAt ℝ (fun z : Point 2 => z j) x :=
    (hasFDerivAt_apply j x).differentiableAt
  change fderiv ℝ (fun z : Point 2 => ∑ i, z i * z i) x v = _
  rw [fderiv_fun_sum (A := fun i (z : Point 2) => z i * z i) (fun i _ => (he i).mul (he i)),
    sum_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (he i) (he i), (hasFDerivAt_apply i x).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, two_mul]

theorem slope_sq (x : Point 2) (d : Fin 3) : slope x d sqLength = 2 * x d := by
  rw [slope, derivative_sq, basis, dotProduct_single, mul_one]

theorem slope_product {x : Point 2} (d : Fin 3) {f g : Point 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    slope x d (fun u => f u * g u) = slope x d f * g x + f x * slope x d g := by
  simp only [slope, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem slope_sum {x : Point 2} (d : Fin 3) {f : Fin 3 → Point 2 → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    slope x d (fun u => ∑ i, f i u) = ∑ i, slope x d (f i) := by
  simp only [slope, fderiv_fun_sum (A := f) (fun i _ => hf i), sum_apply]

theorem frame_diff (x : Point 2) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => frame z i j) x :=
  ((differentiable_sq x).mul_const _).sub
    (((hasFDerivAt_apply i x).differentiableAt.const_mul _).mul
      (hasFDerivAt_apply j x).differentiableAt)

theorem slope_frame (x : Point 2) (i j d : Fin 3) :
    slope x d (fun z => frame z i j) = frameGradient x i j d := by
  have he (k : Fin 3) : DifferentiableAt ℝ (fun z : Point 2 => z k) x :=
    (hasFDerivAt_apply k x).differentiableAt
  rw [slope]
  unfold frame
  rw [fderiv_fun_sub (g := fun z : Point 2 => 2 * z i * z j) ((differentiable_sq x).mul_const (delta i j))
    (((he i).const_mul 2).mul (he j)), fderiv_mul_const (differentiable_sq x),
    fderiv_fun_mul ((he i).const_mul 2) (he j), fderiv_const_mul (he i),
    (hasFDerivAt_apply i x).fderiv, (hasFDerivAt_apply j x).fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    basis_apply, derivative_sq, frameGradient]
  rw [basis, dotProduct_single]
  ring

end StressTensor.Conservation.Inversion
end
