module

public import StressTensor.Experiment.Basic
public import StressTensor.Magnetic
import Mathlib.Tactic.Ring

/-! Change of magnetic units under dilation. Both normalized two-point
functions are evaluated at exactly the same integer separation. The
dilation can itself vary along the positive real mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Scale

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

def factor (z : ℝ → NormalizationFactor) (Δ r a : ℝ) : ℝ :=
  (z a : ℝ) / (z (a/r) : ℝ) * r^Δ

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r a : ℝ} {v : ℝ → ℝ}

theorem factor_pos (z : ℝ → NormalizationFactor) (Δ a : ℝ) (hr : 0 < r) :
    0 < factor z Δ r a :=
  mul_pos (div_pos (z a).property (z (a/r)).property) (Real.rpow_pos_of_pos hr _)

theorem moving_mesh (hr : 0 < r) (hv : Tendsto v (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun a : ℝ => a / v a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Pi.div_def, zero_div] using ht.div hv hr.ne'
  filter_upwards [self_mem_nhdsWithin, hv.eventually_const_lt hr] with a ha he using div_pos ha he

theorem mesh (hr : 0 < r) :
    Tendsto (fun a : ℝ => a / r) (𝓝[>] 0) (𝓝[>] 0) :=
  moving_mesh hr tendsto_const_nhds

theorem unit_ratio (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun a : ℝ => (z a : ℝ) / (z (a / v a) : ℝ)) (𝓝[>] 0) (𝓝 ((r^Δ)⁻¹)) := by
  have hn := (axial_limit h.1.1 h.2.1.nonzero h.2.2.1 hr hv).sqrt
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le,
    show (-2 * Δ) * (1 / 2) = -Δ by ring, Real.rpow_neg hr.le] at hn
  have hd := (axial_unit h.1.1 h.2.1.nonzero h.2.2.1).comp (moving_mesh hr hv)
  have ht := hn.div hd one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne one_ne_zero] with a ha
  simp only [Function.comp_apply, one_div, inv_div] at ha
  have hu : Real.sqrt (axialCorrelation ν ⌊v a / a⌋₊) ≠ 0 := right_ne_zero_of_mul ha
  rw [Pi.div_apply, Function.comp_apply, one_div, inv_div, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (z a).property.le, mul_div_mul_right _ _ hu]

theorem factor_moving (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun a => factor z Δ (v a) a) (𝓝[>] 0) (𝓝 1) := by
  have ht := (unit_ratio h hr hv).mul (hv.rpow_const (p := Δ) (Or.inl hr.ne'))
  rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr Δ).ne'] at ht
  exact ht

theorem factor_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) :
    Tendsto (factor z Δ r) (𝓝[>] 0) (𝓝 1) :=
  factor_moving h hr tendsto_const_nhds

theorem factor_pow_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) (m : ℕ) :
    Tendsto (fun a => factor z Δ r a ^ m) (𝓝[>] 0) (𝓝 1) := by
  simpa only [one_pow] using (factor_limit h hr).pow m

end StressTensor.Experiment.Scale
end
