module

public import StressTensor.Lower.Radial.Local
public import StressTensor.Bump.Uniform.Finite
public import StressTensor.Contact.Affine
public import StressTensor.Contact.Coarse
public import StressTensor.Ward.Test
import Mathlib.Data.Matrix.Basis

/-! At fixed mesh the actual affine cell functional on a compact set is
a finite tensor sampling measure. Its linearity and order zero require
no uniform control of the cell size or of the sampling weights. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Contact (affineCut coarse physicalBox)
open StressTensor.Bump.Uniform (sampleSum LocalLinear of_samples)

variable {m : ℕ} {f : Fin m → RealTest} {a : ℝ} {P : Tensor → Unit.Cell}
    {K : Set (Point 2)}

private def magnetic (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (ρ a : ℝ) (o : Site) (σ : SpinConfiguration) : ℝ :=
  ∏ i, ∑' y, if ⌈ρ/a⌉₊ ≤ latticeRadius (y-o) then
    ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0

private theorem magnetic_local (z : ℝ → NormalizationFactor) (hf : IsCompactFamily f)
    (ρ : ℝ) (ha : 0 < a) (o : Site) :
    ∃ D, SpinLocal D (magnetic z f ρ a o) := by
  classical
  obtain ⟨S,hS⟩ := Agreement.finite_magnetic ha hf
  refine ⟨Finset.univ.biUnion S,?_⟩
  intro σ τ h
  refine Finset.prod_congr rfl fun i hi => tsum_congr fun y => ?_
  by_cases hy : y ∈ S i
  · simp only [spinValue, h y (Finset.mem_biUnion.mpr ⟨i,hi,hy⟩)]
  simp only [hS i y hy,mul_zero,zero_mul]

private def traceless : Tensor →ₗ[ℝ] Tensor where
  toFun A := A - (A.trace / 3) • (1 : Tensor)
  map_add' := by
    intro A B
    rw [Matrix.trace_add,add_div,add_smul,add_sub_add_comm]
  map_smul' := by
    intro c A
    rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc,mul_smul,RingHom.id_apply,smul_sub]

private theorem cell_linear (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hp : Unit.Cell.Covariant P) (hf : IsCompactFamily f) (ρ : ℝ) (ha : 0 < a) (o : Site) :
    ∃ T : Tensor →ₗ[ℝ] ℝ, ∀ A, T A =
      ∫ σ, shiftReading o ((P A).value a⁻¹) σ * magnetic z f ρ a o σ ∂ν.val.toMeasure := by
  obtain ⟨D,hD⟩ := magnetic_local z hf ρ ha o
  have hi (A : Tensor) : Integrable (fun σ =>
      shiftReading o ((P A).value a⁻¹) σ * magnetic z f ρ a o σ) ν.val.toMeasure :=
    ((((P A).support a⁻¹).shift o).product hD).integrable ν.val
  let T (A : Tensor) :=
    ∫ σ, shiftReading o ((P A).value a⁻¹) σ * magnetic z f ρ a o σ ∂ν.val.toMeasure
  refine ⟨⟨⟨T,?_⟩,?_⟩,fun _ => rfl⟩
  · intro A B
    rw [show T (A+B) = _ from rfl]
    unfold T
    rw [← integral_add (hi A) (hi B),hp.add]
    simp only [shiftReading,Pi.add_apply,add_mul]
  intro c A
  simp only [T,hp.smul,shiftReading,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
    RingHom.id_apply]

private theorem matrix_entry (T : Tensor →ₗ[ℝ] ℝ) (A : Tensor) :
    T A = contract (Matrix.of fun i j => T (Matrix.single i j 1)) A := by
  conv => lhs; rw [Matrix.matrix_eq_sum_single A]
  simp only [contract,map_sum,Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (A i j) = A i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul,mul_comm]

theorem affine_samples (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hp : Unit.Cell.Covariant P) (hf : IsCompactFamily f) (ρ : ℝ) (ha : 0 < a)
    (hK : IsCompact K) :
    ∃ (D : Finset Site) (W : Site → Tensor), ∀ H : Point 2 → Tensor, tsupport H ⊆ K →
      affineCut ν z P (Ward.project H) f ρ a = sampleSum D (latticePoint a) W H := by
  choose T hT using cell_linear ν z hp hf ρ ha
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let L := fun o => (T o).comp traceless
  refine ⟨physicalBox R a,fun o => Matrix.of fun i j => L o (Matrix.single i j 1),
    fun H hs => ?_⟩
  rw [affineCut,tsum_eq_sum (s := physicalBox R a)]
  · refine Finset.sum_congr rfl fun o _ => ?_
    exact (hT o (traceless (H (latticePoint a o)))).symm.trans (matrix_entry (L o) _)
  intro o ho
  have he : H (latticePoint a o) = 0 :=
    by_contra fun hn => ho (Contact.mem_physicalBox ha (hR _ (hs (subset_tsupport H hn))))
  simp [Ward.project,he,Contact.value_zero hp,shiftReading]

theorem affine_order (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hp : Unit.Cell.Covariant P) (hf : IsCompactFamily f) (ρ : ℝ) (ha : 0 < a)
    (hK : IsCompact K) :
    LocalLinear (fun H => affineCut ν z P (Ward.project H) f ρ a) K ∧
    Mollifier.Order (fun H => affineCut ν z P (Ward.project H) f ρ a) K 0 := by
  obtain ⟨D,W,he⟩ := affine_samples ν z hp hf ρ ha hK
  exact of_samples D (latticePoint a) W fun H _ => he H

theorem coarse_local (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hf : IsCompactFamily f) (ω h : ℝ) (ha : 0 < a) (hK : IsCompact K) :
    Local (fun H => affineCut ν z (coarse ν ω h) (Ward.project H) f 0 a) K 0 := by
  obtain ⟨hl,C,hC,ho⟩ := affine_order ν z (Contact.coarse_covariant ν ω h) hf 0 ha hK
  exact ⟨fun H G hH hG => hl H G hH.smooth hG.smooth hH.support hG.support,
    C,hC,fun H hH => ho H hH.smooth hH.support⟩

end StressTensor.Lower.Radial
end
