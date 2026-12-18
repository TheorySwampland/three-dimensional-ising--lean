module

public import StressTensor.Native.Cut.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed physical mesh ratio bounds the L² norm of the full weighted
source. Only the eventual exterior operator bound must remain uniform
when this ratio subsequently goes to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

variable {B : ℝ}

theorem term_norm (i : Site) (hB : 0 ≤ B)
    (hb : (∫ σ, affineIncrement ν s M A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2) :
    ‖term ν s M i A‖ ≤ (s:ℝ)^(-3:ℝ) * B := by
  change ‖Mirror.reading ν ((fixed_local ν s M A).shift i)‖ ≤ _
  rw [Unit.shifted_norm (fixed_local ν s M A) i]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Mirror.reading_norm_sq ν (fixed_local ν s M A),mul_pow]
  simp only [Affine.fixed, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem source_bound (ρ : RealTest) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hb : (∫ σ, affineIncrement ν s M A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2) :
    ‖source ν ρ R s M A‖ ≤ 27 * ‖ρ.toBoundedContinuousFunction‖ * (R / s)^3 * B := by
  have hsub : innerBox R ⊆ box ⌊R⌋₊ :=
    fun _ hh => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hh).trans (Nat.floor_mono (by linarith)))
  have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun (i : Site) _ _ => abs_nonneg (ρ (latticePoint R⁻¹ i)))).trans (Unit.window_count ρ hR)
  rw [source_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun i => |ρ (latticePoint R⁻¹ i)| * ((s:ℝ)^(-3:ℝ) * B)) ?_).trans ?_)
  · intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (term_norm i hB hb) (abs_nonneg _)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (s:ℝ)^(-3:ℝ) * B)).trans_eq ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_pow, div_eq_mul_inv]
  ring

theorem source_bounded (ρ : RealTest) (ha : IsVanishingMesh a)
    {s : ℕ → ℕ} {M : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hod : ∀ᶠ n in atTop, Odd (s n)) (hm : ∀ᶠ n in atTop, 4 ≤ M n)
    (hδ : ∃ D : ℝ, ∀ᶠ n in atTop, (a n)⁻¹ / (s n : ℝ) ≤ D)
    (hu : MassBound ν A) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖source ν ρ (a n)⁻¹ (s n) (M n) A‖ ≤ C := by
  obtain ⟨D,hD⟩ := hδ
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨27 * ‖ρ.toBoundedContinuousFunction‖ * D^3 * B,?_⟩
  filter_upwards [hs.eventually hb,hod,hm,hD,ha.2.eventually_le_const one_pos]
    with n hn ho hM hd h1
  have hp := ha.1 n
  have hr : 1 ≤ (a n)⁻¹ := one_le_inv₀ hp |>.mpr h1
  exact (source_bound ρ hr hB (hn ho _ hM)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd _) (by positivity)) hB)

theorem outer_subset {r : ℝ} (hr : 1/4 ≤ r) {n : ℕ} (ha : 0 < a n) :
    outerBox (a n)⁻¹ ⊆ Kernel.inner a (fun _ => 0) r n := by
  intro i hi
  rw [Kernel.mem_inner,sub_zero]
  refine (mem_box_iff_latticeRadius_le.mp hi).trans (Nat.floor_mono ?_)
  rw [div_eq_mul_inv r,div_eq_mul_inv, mul_comm (a n)⁻¹]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hr) (inv_pos.mpr ha).le

theorem supported (ρ : RealTest) (A : Tensor) (ha : IsVanishingMesh a)
    {s : ℕ → ℕ} {M : ℕ → ℝ}
    (hM : ∀ᶠ n in atTop, 0 ≤ M n)
    (hfit : ∀ᶠ n in atTop, (s n:ℝ) * M n ≤ (a n)⁻¹/16) :
    Fourier.Supported a (fun n => source ν ρ (a n)⁻¹ (s n) (M n) A) := by
  filter_upwards [hM,hfit] with n hm hf
  refine ⟨_,?_,source_ae ν ρ (a n)⁻¹ (s n) (M n) A⟩
  exact (raw_local (inv_pos.mpr (ha.1 n)) hm hf).mono
    (outer_subset (by norm_num) (ha.1 n))

end StressTensor.Native.Cut
end
