module

public import StressTensor.IsingIII.WardCharge.Surface.Basic
import StressTensor.IsingIII.WardCharge.Conformal.Geometry
import StressTensor.IsingIII.WardCharge.Conformal.Window
import StressTensor.Conservation.Inversion.Kernel
import Mathlib.Tactic.Ring

/-! The normal stress flux is a linear functional of its normal even
before imposing separation. Its three components form a smooth current
away from all background points. -/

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

def current (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (u : Point 2) : Point 2 :=
  fun d => flux K x y A g u (Pi.single d 1)

private def tractionLinear (g : Generator) (u : Point 2) : Point 2 →ₗ[ℝ] Tensor where
  toFun := traction g u
  map_add' a b := by
    ext i j
    simp only [traction, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    ring
  map_smul' c a := by
    ext i j
    simp only [traction, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    ring

theorem current_dot (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (u n : Point 2) : current K x y A g u ⬝ᵥ n = flux K x y A g u n := by
  let L := (first K u x y A).comp (tractionLinear g u)
  have he (a : Point 2) : flux K x y A g u a = L a := (first_apply A _).symm
  have hn : (∑ i, n i • (Pi.single i 1 : Point 2)) = n := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  simp only [dotProduct, current, he]
  conv => rhs; rw [← hn, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem component_smooth (hK : IsSmoothOffDiagonal K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (i j : Fin 3) :
    ContDiffAt ℝ 1 (component K x y A i j) u := by
  have hc : ContDiffAt ℝ 1 (fun t : Point 2 => (Fin.cons t x : Config 2 (k+1))) u := by
    refine contDiffAt_pi.mpr fun d => ?_
    cases d using Fin.cases with
    | zero => exact contDiffAt_id
    | succ d => exact contDiffAt_const
  have ht := (hK (k+1) m (Fin.cons (Matrix.single i j 1) A)).contDiffAt
    ((Conformal.separated_open _ _).mem_nhds (x := (Fin.cons u x,y)) hs)
  exact (ht.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp u (hc.prodMk (contDiffAt_const (c := y)))

theorem current_smooth (hK : IsSmoothOffDiagonal K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (g : Generator) :
    ContDiffAt ℝ 1 (current K x y A g) u := by
  have hv (i : Fin 3) : ContDiffAt ℝ 1 (fun z => ConformalCharge.velocity g z i) u :=
    ((contDiff_pi.mp (Conformal.velocity_smooth g) i).contDiffAt).of_le (by simp)
  refine contDiffAt_pi.mpr fun d => ?_
  simp only [current, flux, ← first_apply, first_expansion, traction, Matrix.of_apply]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((((hv i).mul contDiffAt_const).add ((hv j).mul contDiffAt_const)).div_const 2).mul
    (component_smooth hK hs A i j)

end StressTensor.IsingIII.WardCharge.Surface
end
