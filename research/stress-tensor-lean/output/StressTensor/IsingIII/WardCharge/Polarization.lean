module

public import StressTensor.IsingIII.WardCharge.Basic
import StressTensor.Primary.Span
import StressTensor.TwoPoint.Span

/-! Recover an arbitrary stress polarization from unit dyad differences.
At collisions outside the compact strain window the first polarization is
zero, so the kernel needs no symmetry assumption there. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open DilationCharge

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {q p : Point 2} {χ : RealTest} {A : Fin k → Tensor} {d : ℝ}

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
    integrand K (Fin.cons q x) y (Fin.cons (B + C) A) χ p u =
      integrand K (Fin.cons q x) y (Fin.cons B A) χ p u +
      integrand K (Fin.cons q x) y (Fin.cons C A) χ p u := by
  simpa only [integrand, update_second] using
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_update_add
      (Fin.cons (strainWindow χ p u) (Fin.cons (0 : Tensor) A)) (Fin.succ 0) B C

private theorem integrand_smul_second (t : ℝ) (B : Tensor) (u : Point 2) :
    integrand K (Fin.cons q x) y (Fin.cons (t • B) A) χ p u =
      t * integrand K (Fin.cons q x) y (Fin.cons B A) χ p u := by
  simpa only [integrand, update_second, RingHom.id_apply, smul_eq_mul] using
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_update_smul
      (Fin.cons (strainWindow χ p u) (Fin.cons (0 : Tensor) A)) (Fin.succ 0) t B

private theorem integrand_symmetry_second (hK : IsSymmetricTraceless K)
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (A : Fin k → Tensor) (B : Tensor) (u : Point 2) :
    integrand K (Fin.cons q x) y (Fin.cons B.transpose A) χ p u =
      integrand K (Fin.cons q x) y (Fin.cons B A) χ p u ∧
    integrand K (Fin.cons q x) y (Fin.cons 1 A) χ p u = 0 := by
  by_cases hu : u ∈ tsupport (strainWindow χ p)
  · simpa only [integrand, Fin.cons_succ, Fin.cons_zero, update_second] using
      hK _ _ _ _ (hw u hu) (Fin.cons (strainWindow χ p u) (Fin.cons B A)) (Fin.succ 0)
  have hz (C : Tensor) : integrand K (Fin.cons q x) y (Fin.cons C A) χ p u = 0 :=
    (K (k + 2) m (Fin.cons u (Fin.cons q x)) y).map_coord_zero 0
      (show strainWindow χ p u = 0 from image_eq_zero_of_notMem_tsupport hu)
  exact ⟨(hz _).trans (hz _).symm, hz _⟩

private def defect (d : ℝ)
    (hi : ∀ B, Integrable (integrand K (Fin.cons q x) y (Fin.cons B A) χ p) volume) :
    Tensor →ₗ[ℝ] ℝ where
  toFun B := charge K (Fin.cons q x) y (Fin.cons B A) χ p - d * Primary.head K x y A q B
  map_add' B C := by
    simp only [charge, integrand_add_second, integral_add (hi B) (hi C), Primary.head_add]
    ring
  map_smul' t B := by
    simp only [charge, integrand_smul_second, integral_const_mul, Primary.head_smul,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- A charge fixed on shears is fixed on every polarization of the
distinguished stress. The fused center need not be the dilation center. -/
theorem integral_of_shear (hs : IsSeparated (Fin.cons q x) y) (hK : IsSymmetricTraceless K)
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (hi : ∀ B, Integrable (integrand K (Fin.cons q x) y (Fin.cons B A) χ p) volume)
    (he : ∀ e f : Point 2, radius e = 1 → radius f = 1 →
      charge K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) χ p =
        d * K (k + 1) m (Fin.cons q x) y (Fin.cons (Primary.shear e f) A))
    (B : Tensor) :
    charge K (Fin.cons q x) y (Fin.cons B A) χ p =
      d * K (k + 1) m (Fin.cons q x) y (Fin.cons B A) := by
  let L := defect d hi
  have symm := integrand_symmetry_second hK hw A B
  have h₁ : L 1 = 0 := by
    change charge K _ _ _ _ _ - d * Primary.head K x y A q 1 = 0
    rw [Primary.head_one hK hs, mul_zero, sub_zero]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun u => (symm u).2)
  have ht : L B.transpose = L B := by
    change charge K _ _ _ _ _ - d * Primary.head K x y A q B.transpose =
      charge K _ _ _ _ _ - d * Primary.head K x y A q B
    rw [Primary.head_symm hK hs]
    exact congrArg (· - d * Primary.head K x y A q B)
      (integral_congr_ae (Eventually.of_forall fun u => (symm u).1))
  have hd (e : Point 2) (hu : radius e = 1) : L (Matrix.vecMulVec e e) = 0 :=
    Primary.normal_zero L h₁ hu fun f hf _ => sub_eq_zero.mpr (he e f hu hf)
  have hz : L (B + B.transpose) = 0 :=
    TwoPoint.vanish_of_unit_dyad L (map_add _) (fun c J => map_smul _ c J) hd _ (by
      show (B + B.transpose).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
  rw [map_add, ht, add_self_eq_zero] at hz
  exact sub_eq_zero.mp hz

end StressTensor.IsingIII.WardCharge
end
