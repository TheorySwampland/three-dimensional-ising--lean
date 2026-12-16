module

public import UniqueCFT.Conformal.Radial.Bound
import UniqueCFT.Entropy.Planar.Split.WeightDensity
import Mathlib.Tactic.Ring

/-! An exterior indicator becomes a bounded function when predicted
from the inner ball. Its bound is proportional to its probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Set Entropy.Planar QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U V : Set (Point 2)} {C : ℝ} {B : Set TemperedField}

theorem event_estimate
    (hC : 0 < C)
    (h : ∀ A B : Set TemperedField, MeasurableSet[localField U] A →
      MeasurableSet[localField V] B →
      μ.toMeasure.real (A ∩ B) ≤ C * μ.toMeasure.real A * μ.toMeasure.real B)
    (hb : MeasurableSet[localField V] B)
    {x : Ambient μ} (hx : x ∈ localSpace μ U) :
    |∫ ω in B, x ω ∂μ.toMeasure| ≤ μ.toMeasure.real B * (C * ‖x‖) := by
  let ρ := μ.toMeasure
  let y := indicatorConstLp 2 (localField_le V _ hb) (measure_ne_top ρ B) (1 : ℝ)
  have hq : RecordBound ρ (inferInstance : MeasurableSpace TemperedField) (fun _ => (1:ℝ)) :=
    ⟨aestronglyMeasurable_const,1,.of_forall fun _ => le_of_eq abs_one⟩
  have hd := SplitWeight.bounded_cells (l := 0) (r := C) (localField_le V) (localField_le U)
    hq B hb (by
      intro A ha
      rw [setIntegral_const,smul_eq_mul,mul_one,zero_mul,zero_mul,mul_assoc,
        inter_comm,mul_comm (ρ.real B),← mul_assoc]
      exact ⟨measureReal_nonneg,h _ _ ha hb⟩)
  let Z := condExpL2 ℝ ℝ (μ := ρ) (localField_le U)
  have he : (Z y).val =ᵐ[ρ] ρ[B.indicator (fun _ => (1:ℝ)) | localField U] := by
    have he' := (Lp.memLp y).condExpL2_ae_eq_condExp (𝕜 := ℝ) (localField_le U)
    rw [Lp.toLp_coeFn] at he'
    exact he'.trans (condExp_congr_ae indicatorConstLp_coeFn)
  have hn : ‖(Z y).val‖ ≤ C * ρ.real B := by
    have hp : ∀ᵐ ω ∂ρ, ‖(Z y).val ω‖ ≤ C * ρ.real B := by
      filter_upwards [he,hd] with ω hω hω'
      rw [hω,Real.norm_eq_abs,abs_of_nonneg (by simpa using hω'.1)]
      exact hω'.2
    simpa [measureUnivNNReal] using
      Lp.norm_le_of_ae_bound (mul_nonneg hC.le measureReal_nonneg) hp
  have hu : ⟪(Z y).val,x⟫ = ⟪y,x⟫ :=
    inner_condExpL2_eq_inner_fun (localField_le U) y x
      (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  rw [← L2.inner_indicatorConstLp_one (localField_le V _ hb) (measure_ne_top μ.toMeasure B),
    ← hu]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (by unfold ρ; ring))

end UniqueCFT.Radial
end
