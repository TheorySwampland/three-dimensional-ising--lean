module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
public import StressTensor.IsingIII.WardCharge.Conformal.Polarization
import StressTensor.Primary.Span
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The Ward action is a symmetric traceless linear functional of an
exterior stress polarization. Its position derivative uses the symmetry
identities on a whole neighborhood of the separated configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {q : Point 2} {g : Generator} {χ : RealTest} {A : Fin k → Tensor} {Δ : ℝ}

private theorem value_cons_add (K : MixedKernel) (A : Fin k → Tensor) (B D : Tensor) :
    value (m := m) K (Fin.cons (B + D) A) =
      value K (Fin.cons B A) + value K (Fin.cons D A) := by
  funext z
  simpa only [value, Pi.add_apply, Fin.update_cons_zero] using
    (K (k + 1) m z.1 z.2).map_update_add (Fin.cons (0 : Tensor) A) 0 B D

private theorem value_cons_smul (K : MixedKernel) (A : Fin k → Tensor) (t : ℝ) (B : Tensor) :
    value (m := m) K (Fin.cons (t • B) A) = t • value K (Fin.cons B A) := by
  funext z
  simpa only [value, Pi.smul_apply, RingHom.id_apply, Fin.update_cons_zero] using
    (K (k + 1) m z.1 z.2).map_update_smul (Fin.cons (0 : Tensor) A) 0 t B

private theorem exterior_eq (hq : χ q = 0) (B : Tensor) :
    localAction Δ K (Fin.cons q x) y (Fin.cons B A) g χ =
      fderiv ℝ (value K (Fin.cons B A)) (Fin.cons q x, y) (drift g χ (Fin.cons q x, y)) +
        (weight Δ g χ (Fin.cons q x) y * Primary.head K x y A q B +
          ∑ i, χ (x i) * Primary.head K x y (spinAt g x A i) q B) := by
  rw [localAction, potential, Fin.sum_univ_succ, Fin.cons_zero, hq, zero_mul, zero_add]
  simp only [Fin.cons_succ, spinAt_cons, Primary.head]

/-- A stress at a zero of the cutoff contributes no rotation of its own.
Its polarization varies linearly through all the remaining terms. -/
def exteriorLinear (hK : IsSmoothOffDiagonal K) (hs : IsSeparated (Fin.cons q x) y)
    (hq : χ q = 0) (Δ : ℝ) (A : Fin k → Tensor) (g : Generator) : Tensor →ₗ[ℝ] ℝ where
  toFun B := localAction Δ K (Fin.cons q x) y (Fin.cons B A) g χ
  map_add' B D := by
    have hd (H : Tensor) := (value_smooth hK hs (Fin.cons H A)).differentiableAt (by simp)
    simp only [exterior_eq hq, value_cons_add, fderiv_add (hd B) (hd D), add_apply,
      Primary.head_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t B := by
    have hd := (value_smooth hK hs (Fin.cons B A)).differentiableAt (by simp)
    simp only [exterior_eq hq, value_cons_smul, fderiv_const_smul hd t, smul_apply,
      RingHom.id_apply, smul_eq_mul, Primary.head_smul, mul_left_comm _ t,
      ← Finset.mul_sum, ← mul_add]

theorem exterior_symm (hT : IsSymmetricTraceless K) (hs : IsSeparated (Fin.cons q x) y)
    (hq : χ q = 0) (B : Tensor) :
    localAction Δ K (Fin.cons q x) y (Fin.cons B.transpose A) g χ =
      localAction Δ K (Fin.cons q x) y (Fin.cons B A) g χ := by
  have he : value K (Fin.cons B.transpose A) =ᶠ[𝓝 (Fin.cons q x, y)]
      value K (Fin.cons B A) := by
    filter_upwards [(separated_open (k + 1) m).mem_nhds (x := (Fin.cons q x, y)) hs] with z hz
    simpa only [value, Fin.cons_zero, Fin.update_cons_zero] using
      (hT _ _ _ _ hz (Fin.cons B A) 0).1
  simp only [exterior_eq hq, he.fderiv_eq, Primary.head_symm hT hs]

theorem exterior_one (hT : IsSymmetricTraceless K) (hs : IsSeparated (Fin.cons q x) y)
    (hq : χ q = 0) (A : Fin k → Tensor) :
    localAction Δ K (Fin.cons q x) y (Fin.cons 1 A) g χ = 0 := by
  have he : value K (Fin.cons 1 A) =ᶠ[𝓝 (Fin.cons q x, y)] 0 := by
    filter_upwards [(separated_open (k + 1) m).mem_nhds (x := (Fin.cons q x, y)) hs] with z hz
    simpa only [value, Pi.zero_apply, Fin.update_cons_zero] using
      (hT _ _ _ _ hz (Fin.cons (0 : Tensor) A) 0).2
  simp only [exterior_eq hq, he.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
    Primary.head_one hT hs, mul_zero, Finset.sum_const_zero, add_zero]

/-- The full Ward identity for the exterior stress follows from its
identities on polarizations produced by magnetic pairs. -/
theorem action_of_shear (hK : IsSmoothOffDiagonal K) (hT : IsSymmetricTraceless K)
    (hs : IsSeparated (Fin.cons q x) y) (hq : χ q = 0)
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (hi : ∀ B, Integrable (integrand K (Fin.cons q x) y (Fin.cons B A) g χ) volume)
    (he : ∀ e f : Point 2, radius e = 1 → radius f = 1 →
      charge K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ =
        localAction Δ K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ)
    (B : Tensor) :
    charge K (Fin.cons q x) y (Fin.cons B A) g χ =
      localAction Δ K (Fin.cons q x) y (Fin.cons B A) g χ :=
  integral_of_shear hT hw hi (exteriorLinear hK hs hq Δ A g)
    (fun J => exterior_symm hT hs hq J) (exterior_one hT hs hq A) he B

end StressTensor.IsingIII.WardCharge.Conformal
end
