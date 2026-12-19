module

public import StressTensor.IsingIII.WardCharge.Conformal.Basic
import StressTensor.Primary.Span
import StressTensor.TwoPoint.Span

/-! Determine the conformal charge by comparison with a linear functional.
At collisions outside the compact strain window the first polarization is
zero, so the kernel needs no symmetry assumption there. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {q : Point 2} {g : Generator} {χ : RealTest} {A : Fin k → Tensor}

private theorem update_second (H B : Tensor) (A : Fin k → Tensor) (J : Tensor) :
    Function.update (Fin.cons H (Fin.cons B A) : Fin (k + 2) → Tensor) (Fin.succ 0) J =
      Fin.cons H (Fin.cons J A) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Function.update_of_ne (mt Fin.succ_inj.mp (Fin.succ_ne_zero i))]
      simp only [Fin.cons_succ]

private theorem integrand_add_second (B C : Tensor) (u : Point 2) :
    integrand K (Fin.cons q x) y (Fin.cons (B + C) A) g χ u =
      integrand K (Fin.cons q x) y (Fin.cons B A) g χ u +
      integrand K (Fin.cons q x) y (Fin.cons C A) g χ u := by
  simpa only [integrand, update_second] using
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_update_add
      (Fin.cons (strainWindow g χ u) (Fin.cons (0 : Tensor) A)) (Fin.succ 0) B C

private theorem integrand_smul_second (t : ℝ) (B : Tensor) (u : Point 2) :
    integrand K (Fin.cons q x) y (Fin.cons (t • B) A) g χ u =
      t * integrand K (Fin.cons q x) y (Fin.cons B A) g χ u := by
  simpa only [integrand, update_second, RingHom.id_apply, smul_eq_mul] using
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_update_smul
      (Fin.cons (strainWindow g χ u) (Fin.cons (0 : Tensor) A)) (Fin.succ 0) t B

private theorem integrand_symmetry_second (hK : IsSymmetricTraceless K)
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (A : Fin k → Tensor) (B : Tensor) (u : Point 2) :
    integrand K (Fin.cons q x) y (Fin.cons B.transpose A) g χ u =
      integrand K (Fin.cons q x) y (Fin.cons B A) g χ u ∧
    integrand K (Fin.cons q x) y (Fin.cons 1 A) g χ u = 0 := by
  by_cases hu : u ∈ tsupport (strainWindow g χ)
  · simpa only [integrand, Fin.cons_succ, Fin.cons_zero, update_second] using
      hK _ _ _ _ (hw u hu) (Fin.cons (strainWindow g χ u) (Fin.cons B A)) (Fin.succ 0)
  have hz (C : Tensor) : integrand K (Fin.cons q x) y (Fin.cons C A) g χ u = 0 :=
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_coord_zero 0
      (show strainWindow g χ u = 0 from image_eq_zero_of_notMem_tsupport hu)
  exact ⟨(hz _).trans (hz _).symm, hz _⟩

/-- Dependence of the conformal charge on the leading stress polarization. -/
def chargeLinear
    (hi : ∀ B, Integrable (integrand K (Fin.cons q x) y (Fin.cons B A) g χ) volume) :
    Tensor →ₗ[ℝ] ℝ where
  toFun B := charge K (Fin.cons q x) y (Fin.cons B A) g χ
  map_add' B C := by
    simp only [charge, integrand_add_second, integral_add (hi B) (hi C)]
  map_smul' t B := by
    simp only [charge, integrand_smul_second, integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- A symmetric traceless linear functional is determined by its values
on differences of dyads of unit vectors. -/
theorem zero_of_shear (L : Tensor →ₗ[ℝ] ℝ)
    (hL : ∀ B : Tensor, L B.transpose = L B) (h1 : L 1 = 0)
    (he : ∀ e f : Point 2, radius e = 1 → radius f = 1 → L (Primary.shear e f) = 0)
    (B : Tensor) : L B = 0 := by
  have hd (e : Point 2) (hu : radius e = 1) : L (Matrix.vecMulVec e e) = 0 :=
    Primary.normal_zero L h1 hu fun f hf _ => he e f hu hf
  have hz : L (B + B.transpose) = 0 :=
    TwoPoint.vanish_of_unit_dyad L (map_add _) (fun c J => map_smul _ c J) hd _ (by
      show (B + B.transpose).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
  rwa [map_add, hL B, add_self_eq_zero] at hz

/-- A conformal charge and a symmetric traceless functional agreeing on
the magnetic pair polarizations agree on all tensors. -/
theorem integral_of_shear (hK : IsSymmetricTraceless K)
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (hi : ∀ B, Integrable (integrand K (Fin.cons q x) y (Fin.cons B A) g χ) volume)
    (L : Tensor →ₗ[ℝ] ℝ) (hL : ∀ B : Tensor, L B.transpose = L B) (h1 : L 1 = 0)
    (he : ∀ e f : Point 2, radius e = 1 → radius f = 1 →
      charge K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ = L (Primary.shear e f))
    (B : Tensor) :
    charge K (Fin.cons q x) y (Fin.cons B A) g χ = L B := by
  refine sub_eq_zero.mp (zero_of_shear (chargeLinear hi - L) ?_ ?_ ?_ B)
  · intro J
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hL]
    exact congrArg (· - L J) (integral_congr_ae
      (Eventually.of_forall fun u => (integrand_symmetry_second hK hw A J u).1))
  · rw [LinearMap.sub_apply, h1, sub_zero]
    exact integral_eq_zero_of_ae
      (Eventually.of_forall fun u => (integrand_symmetry_second hK hw A B u).2)
  · exact fun e f hu hv => sub_eq_zero.mpr (he e f hu hv)

end StressTensor.IsingIII.WardCharge.Conformal
end
