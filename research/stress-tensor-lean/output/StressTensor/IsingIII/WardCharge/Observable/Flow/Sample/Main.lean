module

public import StressTensor.IsingIII.WardCharge.Observable.Flow.Sample.Growth
public import UniqueCFT.Conformal.Radial.Space

/-! The weighted pullback acts continuously on all Schwartz tests.
Its transpose transports field samples, and hence local observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField measurable_localField measurable_eval)
open UniqueCFT.Radial (inside)
open scoped Topology ContDiff

variable {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v) (hv : IsCompactFamily v)

/-- Extension of the compact test action to the full Schwartz space. -/
def transport (Δ t : ℝ) : RealTest →L[ℝ] RealTest :=
  (SchwartzMap.smulLeftCLM ℝ (B.weight Δ t)).comp
    (SchwartzMap.compCLM ℝ (flow_growth B hv t) (flow_lower_bound B hv t))

theorem transport_apply (Δ t : ℝ) (f : RealTest) (x : Point 2) :
    transport B hv Δ t f x = B.weight Δ t x * f (B.φ t x) := by
  rw [transport, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (weight_growth B hv Δ t)]
  rfl

/-- Transport of the tempered field by duality. -/
def sample (Δ t : ℝ) : TemperedField →L[ℝ] TemperedField :=
  ContinuousLinearMap.precomp ℝ (transport B hv Δ t)

theorem sample_apply (Δ t : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (φ : TemperedField) : sample B hv Δ t φ f = φ (B.act Δ t f hf) := by
  change φ (transport B hv Δ t f) = _
  apply congrArg φ
  exact SchwartzMap.ext (transport_apply B hv Δ t f)

theorem sample_zero (Δ : ℝ) (φ : TemperedField) : sample B hv Δ 0 φ = φ := by
  ext f
  change φ (transport B hv Δ 0 f) = φ f
  apply congrArg φ
  apply SchwartzMap.ext
  intro x
  rw [transport_apply, B.zero, B.weight_zero, one_mul]

/-- The local group law holds on arbitrary tempered fields. -/
theorem sample_add (Δ : ℝ) {t : ℝ} (ht : |t| < B.r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ φ : TemperedField,
      sample B hv Δ (t + s) φ = sample B hv Δ t (sample B hv Δ s φ) := by
  filter_upwards [B.weight_add Δ ht, B.add t ht] with s hw ha φ
  ext f
  change φ (transport B hv Δ (t + s) f) = φ (transport B hv Δ s (transport B hv Δ t f))
  apply congrArg φ
  apply SchwartzMap.ext
  intro x
  rw [transport_apply, transport_apply, transport_apply, hw, ha, mul_assoc]

/-- The transported observation uses only the available magnetic record. -/
theorem local_sample (Δ : ℝ) {r t : ℝ}
    (hs : ∀ (f : RealTest) (hf : HasCompactSupport ⇑f), tsupport ⇑f ⊆ inside r →
      tsupport ⇑(B.act Δ t f hf) ⊆ inside (2 * r)) :
    Measurable[localField (inside (2 * r)), localField (inside r)] (sample B hv Δ t) := by
  let _ : MeasurableSpace TemperedField := localField (inside (2 * r))
  refine measurable_localField fun f hf hU => ?_
  simp_rw [sample_apply B hv Δ t f hf]
  have hc : HasCompactSupport ⇑(B.act Δ t f hf) := (hf.comp_homeomorph (B.φ t)).mul_left
  exact measurable_eval hc (hs f hf hU)

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
