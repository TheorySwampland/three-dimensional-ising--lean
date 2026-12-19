module

public import StressTensor.IsingIII.WardCharge.Surface.Current.Basic
import StressTensor.IsingIII.WardCharge.Conformal.Geometry
import StressTensor.Conservation.Inversion.Kernel
import StressTensor.Primary.Span
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The separated current is divergence free. The derivative of the
kernel vanishes by conservation after contraction, while the symmetric
traceless stress annihilates the conformal velocity gradient. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open Conservation.Inversion (first first_apply first_expansion component)

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m} {u : Point 2}

private theorem first_transpose (ht : IsSymmetricTraceless K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (B : Tensor) :
    first K u x y A B.transpose = first K u x y A B := by
  rw [first_apply, first_apply]
  exact Primary.head_symm ht hs A B

private theorem current_entry (ht : IsSymmetricTraceless K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (g : Generator) (i : Fin 3) :
    current K x y A g u i =
      ∑ j, ConformalCharge.velocity g u j * component K x y A i j u := by
  let H := Matrix.vecMulVec (Pi.single i 1 : Point 2) (ConformalCharge.velocity g u)
  have he : traction g u (Pi.single i 1) = (1 / 2 : ℝ) • (H.transpose + H) := by
    ext a b
    simp only [traction, H, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hh : current K x y A g u i = first K u x y A H := by
    rw [current, flux, ← first_apply, he, map_smul, map_add, first_transpose ht hs, smul_eq_mul]
    ring
  rw [hh, first_expansion]
  simp [H, Matrix.vecMulVec_apply, Pi.single_apply, ite_mul]

private theorem velocity_contraction (ht : IsSymmetricTraceless K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (g : Generator) :
    (∑ i, ∑ j, component K x y A i j u *
      fderiv ℝ (fun z => ConformalCharge.velocity g z j) u (Pi.single i 1)) = 0 := by
  have htr : first K u x y A 1 = 0 := by
    rw [first_apply]
    exact Primary.head_one ht hs A
  have hsk : first K u x y A (rotation g u) = 0 := by
    have h := first_transpose ht hs A (rotation g u)
    rw [Conformal.rotation_skew, map_neg] at h
    linarith
  have hz : first K u x y A (dilation g u • (1 : Tensor) + (rotation g u).transpose) = 0 := by
    rw [map_add, map_smul, htr, smul_zero, first_transpose ht hs, hsk, zero_add]
  rw [first_expansion] at hz
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Conformal.partial_velocity, mul_comm (component _ _ _ _ _ _ _)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Pi.single_apply, Matrix.one_apply, eq_comm]

private theorem current_partial (hK : IsSmoothOffDiagonal K) (ht : IsSymmetricTraceless K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (g : Generator) (i : Fin 3) :
    fderiv ℝ (fun z => current K x y A g z i) u (Pi.single i 1) =
      ∑ j, (ConformalCharge.velocity g u j *
          fderiv ℝ (component K x y A i j) u (Pi.single i 1) +
        component K x y A i j u *
          fderiv ℝ (fun z => ConformalCharge.velocity g z j) u (Pi.single i 1)) := by
  have hloc : (fun z => current K x y A g z i) =ᶠ[𝓝 u] fun z =>
      ∑ j, ConformalCharge.velocity g z j * component K x y A i j z :=
    (Conservation.head_eventually hs).mono fun _ hz => current_entry ht hz A g i
  have hv (j : Fin 3) : DifferentiableAt ℝ (fun z => ConformalCharge.velocity g z j) u :=
    (contDiff_pi.mp (Conformal.velocity_smooth g) j).differentiable (by simp) u
  have hm (j : Fin 3) : DifferentiableAt ℝ (component K x y A i j) u :=
    Conservation.head_diff hK hs A (Matrix.single i j 1)
  rw [hloc.fderiv_eq, fderiv_fun_sum
    (A := fun j z => ConformalCharge.velocity g z j * component K x y A i j z)
    (fun j _ => (hv j).mul (hm j)), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hv j) (hm j)]
  rfl

/-- The conserved contraction holds locally at every separated point.
No regularity at a background insertion is needed. -/
theorem current_conserved (hK : IsSmoothOffDiagonal K) (ht : IsSymmetricTraceless K)
    (hd : IsConserved K) (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor)
    (g : Generator) :
    (∑ i : Fin 3, fderiv ℝ (fun z => current K x y A g z i) u (Pi.single i 1)) = 0 := by
  have hdiv (j : Fin 3) :
      (∑ i, fderiv ℝ (component K x y A i j) u (Pi.single i 1)) = 0 := by
    have h := hd _ _ _ _ hs (Fin.cons (0 : Tensor) A) 0 j
    simp only [Fin.update_cons_zero, Fin.cons_zero] at h
    exact h
  simp only [current_partial hK ht hs A g, Finset.sum_add_distrib]
  rw [velocity_contraction ht hs A g, add_zero, Finset.sum_comm]
  simp only [← Finset.mul_sum, hdiv, mul_zero, Finset.sum_const_zero]

end StressTensor.IsingIII.WardCharge.Surface
end
