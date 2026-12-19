module

public import StressTensor.IsingIII.WardCharge.Conformal.Global.Frame
public import StressTensor.IsingIII.WardCharge.Conformal.Global.Multilinear
import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Infinitesimal conformal covariance for arbitrary finite mixed
configurations. The argument uses only the local orbit of the specified
configuration and the separated smoothness of the given kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {Δ : ℝ} {K : MixedKernel} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {A : Fin k → Tensor} {g : Generator} {M : Motion}

private theorem motion_zero (hx : ∀ i, M.At g (x i)) : M.point 0 ∘ x = x :=
  funext fun i => (hx i).point_zero

private theorem tensor_zero (hx : ∀ i, M.At g (x i)) (A : Fin k → Tensor) :
    (fun i => transform (M.frame 0 (x i)) (A i)) = A := by
  funext i
  simp [transform, (hx i).frame_zero]

private theorem point_deriv (hx : ∀ i, M.At g (x i)) :
    HasDerivAt (fun t => M.point t ∘ x) (ConformalCharge.velocity g ∘ x) 0 :=
  hasDerivAt_pi.mpr fun i => (hx i).point_deriv

private theorem fixed_deriv (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (hx : ∀ i, M.At g (x i)) (hy : ∀ j, M.At g (y j)) (A : Fin k → Tensor) :
    HasDerivAt (fun t => K k m (M.point t ∘ x) (M.point t ∘ y) A)
      (fderiv ℝ (fun z : Config 2 k × Config 2 m => K k m z.1 z.2 A)
        (x,y) (ConformalCharge.velocity g ∘ x, ConformalCharge.velocity g ∘ y)) 0 := by
  have ho : IsOpen {z : Config 2 k × Config 2 m | IsSeparated z.1 z.2} :=
    (UniqueCFT.isOpen_distinct_config (k + m)).preimage (Fin.continuous_append k m)
  have hd := ((hK k m A).contDiffAt (ho.mem_nhds (x := (x,y)) hs)).differentiableAt (by simp)
  have hp := (point_deriv hx).prodMk (point_deriv hy)
  have he : (M.point 0 ∘ x, M.point 0 ∘ y) = (x,y) := by
    rw [motion_zero hx, motion_zero hy]
  rw [← he] at hd
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [he] at hh
  exact hh

/-- Differentiate the conformal transform along a realization of the
generator at the insertion points. -/
theorem hasDerivAt_globalAction (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (hx : ∀ i, M.At g (x i)) (hy : ∀ j, M.At g (y j)) (A : Fin k → Tensor) (Δ : ℝ) :
    HasDerivAt (fun t =>
      (∏ i, M.scale t (x i) ^ 3) * (∏ j, M.scale t (y j) ^ Δ) *
        K k m (M.point t ∘ x) (M.point t ∘ y) (fun i => transform (M.frame t (x i)) (A i)))
      (globalAction Δ K g x y A) 0 := by
  have hp := hasDerivAt_moving_tensor
    (F := fun t => K k m (M.point t ∘ x) (M.point t ∘ y))
    (A := fun t i => transform (M.frame t (x i)) (A i))
    (B := fun i => rotation g (x i) * A i - A i * rotation g (x i))
    (fixed_deriv hK hs hx hy) (fun i => (hx i).transform_deriv_entry (A i))
  refine ((orbit_scale_deriv hx hy Δ).fun_mul hp).congr_deriv ?_
  simp only [motion_zero hx, motion_zero hy, tensor_zero hx, fun i => (hx i).scale_zero,
    fun j => (hy j).scale_zero, one_pow, Real.one_rpow, Finset.prod_const_one, one_mul,
    globalAction]
  rw [← add_assoc, add_comm _ (fderiv ℝ _ _ _)]

/-- The global Ward action vanishes on every finite mixed configuration
carried by a conformal orbit. -/
theorem globalAction_zero (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (hM : HasOrbit Δ K g x y A) : globalAction Δ K g x y A = 0 := by
  obtain ⟨M, hx, hy, he⟩ := hM
  exact (hasDerivAt_globalAction hK hs hx hy A Δ).unique
    ((hasDerivAt_const 0 (K k m x y A)).congr_of_eventuallyEq he)

end StressTensor.IsingIII.WardCharge.Conformal
end
