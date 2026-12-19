module

public import StressTensor.IsingIII.WardCharge.Observable.Pair.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! A linear family of observables with a first-moment bound independent
of the translation. The family is stable under insertion of a bounded
measurable weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

namespace Extension

variable {μ : FieldLaw} {r : ℝ} {U : Set (Point 2)}
    {F G Z : TemperedField → ℝ} {x : Point 2} {B : ℝ}

/-- One of the two local arguments is allowed to vary, the other is fixed. -/
structure Slice (μ : FieldLaw) (U : Set (Point 2)) (r : ℝ) where
  eval : (TemperedField → ℝ) →ₗ[ℝ] Point 2 → TemperedField → ℝ
  control : ∃ C : ℝ, ∀ F : TemperedField → ℝ, Measurable[localField U] F →
    Integrable F μ.toMeasure → ∀ x : Point 2, radius x < r / 2 →
      Integrable (eval F x) μ.toMeasure ∧
      (∫ φ, |eval F x φ| ∂μ.toMeasure) ≤ C * ∫ φ, |F φ| ∂μ.toMeasure

namespace Slice

def weighted (S : Slice μ U r) (hZ : Measurable Z) (hb : ∀ φ, |Z φ| ≤ B) : Slice μ U r where
  eval := {
    toFun := fun F x φ => S.eval F x φ * Z φ
    map_add' := by
      intro F G
      funext x φ
      simp only [map_add, Pi.add_apply, add_mul]
    map_smul' := by
      intro c F
      funext x φ
      simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  control := by
    obtain ⟨C,hC⟩ := S.control
    refine ⟨|B| * C, ?_⟩
    intro F hF hf x hx
    obtain ⟨hi, he⟩ := hC F hF hf x hx
    have hw := hi.mul_bdd hZ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
    refine ⟨hw, ?_⟩
    calc
      _ ≤ ∫ φ, |B| * |S.eval F x φ| ∂μ.toMeasure := by
        refine integral_mono hw.abs (hi.abs.const_mul _) fun φ => ?_
        change |S.eval F x φ * Z φ| ≤ _
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hb φ).trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem integrable (S : Slice μ U r) (hF : Measurable[localField U] F)
    (hf : Integrable F μ.toMeasure) (hx : radius x < r / 2) :
    Integrable (S.eval F x) μ.toMeasure := (S.control.choose_spec _ hF hf _ hx).1

def mean (S : Slice μ U r) (F : TemperedField → ℝ) (x : Point 2) : ℝ :=
  ∫ φ, S.eval F x φ ∂μ.toMeasure

theorem mean_add (S : Slice μ U r)
    (hF : Measurable[localField U] F) (hG : Measurable[localField U] G)
    (hf : Integrable F μ.toMeasure) (hg : Integrable G μ.toMeasure) (hx : radius x < r / 2) :
    S.mean (F + G) x = S.mean F x + S.mean G x := by
  simp only [mean, map_add, Pi.add_apply]
  exact integral_add (S.integrable hF hf hx) (S.integrable hG hg hx)

theorem mean_smul (S : Slice μ U r) (c : ℝ) (F : TemperedField → ℝ) (x : Point 2) :
    S.mean (c • F) x = c * S.mean F x := by
  simp only [mean, map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem uniform (S : Slice μ U r) {u : ℕ → TemperedField → ℝ}
    (hF : Measurable[localField U] F) (hf : Integrable F μ.toMeasure)
    (hu : ∀ n, Measurable[localField U] (u n)) (hi : ∀ n, Integrable (u n) μ.toMeasure)
    (ht : Tendsto (fun n => ∫ φ, |u n φ - F φ| ∂μ.toMeasure) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => S.mean (u n)) (S.mean F) atTop (inside (r / 2)) := by
  obtain ⟨C,hC⟩ := S.control
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hl := ht.const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const hε] with n hn x hx
  have hb := (hC (u n - F) ((hu n).sub hF) ((hi n).sub hf) x hx).2
  rw [dist_comm, Real.dist_eq, mean, mean,
    ← integral_sub (S.integrable (hu n) (hi n) hx) (S.integrable hF hf hx)]
  refine abs_integral_le_integral_abs.trans_lt (lt_of_le_of_lt ?_ hn)
  simpa only [map_sub, Pi.sub_apply] using hb

end Slice
end Extension
end StressTensor.IsingIII.WardCharge.Observable
end
