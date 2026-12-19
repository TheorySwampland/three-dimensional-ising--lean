module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! At a cutoff marking one insertion, the joint positional velocity
is the derivative of the embedding of that slot. Only a marked stress
retains the rotation of its polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ} {p : Point 2} {x : Config 2 k} {y : Config 2 m}
    {K : MixedKernel} {χ : RealTest}

private def headMap (n : ℕ) : Point 2 →L[ℝ] Config 2 (n + 1) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.id ℝ (Point 2))
    (0 : Fin n → Point 2 →L[ℝ] Point 2))

private theorem cons_deriv (x : Config 2 k) (p : Point 2) :
    HasFDerivAt (fun u : Point 2 => (Fin.cons u x : Config 2 (k+1))) (headMap k) p := by
  refine (hasFDerivAt_pi (φ := fun i u => (Fin.cons u x : Config 2 (k+1)) i)).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => exact hasFDerivAt_id p
  | succ i => exact hasFDerivAt_const (x i) p

private theorem marked_drift (hp : χ p = 1) (hx : ∀ i, χ (x i) = 0) (g : Generator) :
    (fun i => χ ((Fin.cons p x : Config 2 (k+1)) i) •
      ConformalCharge.velocity g ((Fin.cons p x : Config 2 (k+1)) i)) =
      headMap k (ConformalCharge.velocity g p) := by
  funext i
  cases i using Fin.cases <;> simp [headMap, hp, hx]

/-- A magnetic head contributes its positional derivative and scalar weight. -/
theorem magnetic_head (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x (Fin.cons p y))
    (hχ : DilationCharge.IsCutoff χ p x y) (Δ : ℝ) (A : Fin k → Tensor) (g : Generator) :
    localAction Δ K x (Fin.cons p y) A g χ =
      fderiv ℝ (fun t : Point 2 => K k (m + 1) x (Fin.cons t y) A) p
        (ConformalCharge.velocity g p) +
      Δ * dilation g p * K k (m + 1) x (Fin.cons p y) A := by
  have hp : χ p = 1 := hχ.2.1.eq_of_nhds
  have hx (i) : χ (x i) = 0 := (hχ.2.2.1 i).eq_of_nhds
  have hy (j) : χ (y j) = 0 := (hχ.2.2.2 j).eq_of_nhds
  have hd := ((value_smooth hK hs A).differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_const x p).prodMk (cons_deriv y p))
  have he : fderiv ℝ (fun t : Point 2 => K k (m + 1) x (Fin.cons t y) A) p =
      (fderiv ℝ (value K A) (x, Fin.cons p y)).comp
        ((0 : Point 2 →L[ℝ] Config 2 k).prod (headMap m)) := hd.fderiv
  rw [he, localAction, drift]
  simp only [marked_drift hp hy g]
  simp only [potential, weight, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hp, hx, hy,
    zero_mul, one_mul, zero_smul, Finset.sum_const_zero, mul_zero, zero_add, add_zero]
  rfl

/-- At a stress head the infinitesimal frame action survives in the same slot. -/
theorem stress_head (hK : IsSmoothOffDiagonal K) (hs : IsSeparated (Fin.cons p x) y)
    (hχ : DilationCharge.IsCutoff χ p x y) (Δ : ℝ) (A : Fin k → Tensor) (B : Tensor)
    (g : Generator) :
    localAction Δ K (Fin.cons p x) y (Fin.cons B A) g χ =
      fderiv ℝ (fun t : Point 2 =>
        K (k + 1) m (Fin.cons t x) y (Fin.cons B A)) p (ConformalCharge.velocity g p) +
      3 * dilation g p * K (k + 1) m (Fin.cons p x) y (Fin.cons B A) +
      K (k + 1) m (Fin.cons p x) y
        (Fin.cons (rotation g p * B - B * rotation g p) A) := by
  have hp : χ p = 1 := hχ.2.1.eq_of_nhds
  have hx (i) : χ (x i) = 0 := (hχ.2.2.1 i).eq_of_nhds
  have hy (j) : χ (y j) = 0 := (hχ.2.2.2 j).eq_of_nhds
  have hd := ((value_smooth hK hs (Fin.cons B A)).differentiableAt (by simp)).hasFDerivAt.comp p
    ((cons_deriv x p).prodMk (hasFDerivAt_const y p))
  have he : fderiv ℝ (fun t : Point 2 => K (k + 1) m (Fin.cons t x) y (Fin.cons B A)) p =
      (fderiv ℝ (value K (Fin.cons B A)) (Fin.cons p x, y)).comp
        ((headMap k).prod (0 : Point 2 →L[ℝ] Config 2 m)) := hd.fderiv
  rw [he, localAction, drift]
  simp only [marked_drift hp hx g]
  simp only [potential, weight, spinAt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, hp, hx, hy, zero_mul, one_mul, zero_smul, Finset.sum_const_zero,
    mul_zero, add_zero, add_assoc]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
