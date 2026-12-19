module

public import StressTensor.KernelScale.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A Bochner integral of local readings has a single bounded local
version. The exceptional set for the bound on each integrand may depend
on its spatial coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology
open UniqueCFT.Coupling (localField)
open UniqueCFT.Radial (Ambient)
open KernelScale (space)

variable {μ : FieldLaw} {U K : Set (Point 2)} {F : Point 2 → Ambient μ} {B : ℝ}

private theorem ordered_ambient (μ : FieldLaw) : IsOrderedModule ℝ (Ambient μ) := by
  refine IsOrderedModule.of_smul_nonneg fun c hc f hf => (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [Lp.coeFn_smul c f, (Lp.coeFn_nonneg f).mpr hf] with φ he h
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc h

/-- First integrate in the order on the space of equivalence classes.
No jointly measurable choice of point evaluations is needed. -/
theorem integral_cap (hK : IsCompact K) (hi : Integrable F volume)
    (h0 : ∀ x ∉ K, F x = 0) (hb : ∀ x ∈ K, ∀ᵐ φ ∂μ.toMeasure, |F x φ| ≤ B) :
    ∀ᵐ φ ∂μ.toMeasure, |(∫ x, F x) φ| ≤ volume.real K * B := by
  let : IsOrderedModule ℝ (Ambient μ) := ordered_ambient μ
  let b : Ambient μ := Lp.const 2 μ.toMeasure B
  have hle : ∀ᵐ x ∂volume.restrict K, |F x| ≤ b := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    refine (Lp.coeFn_le _ _).mp ?_
    filter_upwards [Lp.coeFn_abs (F x), Lp.coeFn_const 2 μ.toMeasure B, hb x hx]
      with φ he he' h
    exact he.le.trans (h.trans he'.ge)
  have hc : Integrable (fun _ : Point 2 => b) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hu : |∫ x, F x| ≤ volume.real K • b := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← setIntegral_const]
    apply sup_le
    · exact integral_mono_ae hi.integrableOn hc (hle.mono fun _ h => le_sup_left.trans h)
    rw [← integral_neg]
    exact integral_mono_ae hi.neg.integrableOn hc (hle.mono fun _ h => le_sup_right.trans h)
  filter_upwards [(Lp.coeFn_le _ _).mpr hu, Lp.coeFn_abs (∫ x, F x),
    Lp.coeFn_smul (volume.real K) b, Lp.coeFn_const 2 μ.toMeasure B] with φ h he hs hb'
  rw [he, hs, Pi.smul_apply, smul_eq_mul] at h
  exact h.trans (congrArg (volume.real K * ·) hb').le

/-- Projecting onto local records commutes with integration. -/
theorem integral_local (hi : Integrable F volume) (hl : ∀ x, F x ∈ space μ U) :
    (∫ x, F x) ∈ space μ U := by
  apply Submodule.starProjection_eq_self_iff.mp
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    Submodule.starProjection_eq_self_iff.mpr (hl x))

theorem bounded_version {X : Ambient μ} (hl : X ∈ space μ U) (hB : 0 ≤ B)
    (hb : ∀ᵐ φ ∂μ.toMeasure, |X φ| ≤ B) :
    ∃ Z : TemperedField → ℝ, Measurable[localField U] Z ∧ (∀ φ, |Z φ| ≤ B) ∧
      X =ᵐ[μ.toMeasure] Z := by
  have hm : AEStronglyMeasurable[localField U] X μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hl
  let Z := fun φ => max (-B) (min B (hm.mk X φ))
  have hz : Measurable[localField U] Z :=
    measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable)
  refine ⟨Z,hz,fun φ => abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩,?_⟩
  filter_upwards [hb, hm.ae_eq_mk] with φ h he
  simp only [Z, ← he, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

end StressTensor.IsingIII.WardCharge.Observable
end
