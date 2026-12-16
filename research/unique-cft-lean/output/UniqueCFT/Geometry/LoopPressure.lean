module

public import UniqueCFT.Geometry.LoopTransfer
public import UniqueCFT.Geometry.RepairRemainder

/-! From rotational balance and the unweighted interior error to the
tested torque hypothesis. The fixed angle can be chosen before testing
or taking any limit in the physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}
  {a : ι → ℝ} {p : ι → Ω → LoopReading} {s : ι → Ω → RepairSample}

/-- Input from the lattice rotation identity and the interior estimate.
The mass is multiplied by the aperture before taking the limit. -/
structure PressureControl (l : Filter ι) (μ : ι → Measure Ω) (a : ι → ℝ)
    (p : ι → Ω → LoopReading) (s : ι → Ω → RepairSample) : Prop where
  bulk : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (p i u).bulk = (s i u).bulk
  balance : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (s i u).Balanced (a i)
  finite : ∀ᶠ i in l, Integrable (fun u => (s i u).cost) (μ i)
  small : Tendsto (fun i => a i * ∫ u, (s i u).cost ∂μ i) l (𝓝 0)

namespace PressureControl

/-- Convert the geometric bound into a small tested error. -/
theorem torque (h : PressureControl l μ a p s) (ha : Tendsto a l (𝓝[>] 0)) :
    TestedError l μ (fun i u => (s i u).reduced.torque (a i) (p i u).bulk) := by
  have hh := h.small.const_mul 96
  rw [mul_zero] at hh
  unfold TestedError
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [ha.eventually RepairSample.eventually_torque_bound, h.bulk, h.balance, h.finite]
    with i hbound hbulk hbal hint
  have hg := hint.const_mul (96 * a i)
  rw [← mul_assoc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hg
  filter_upwards [hbulk, hbal] with u hu hv
  rw [Real.norm_eq_abs, hu]
  exact hbound (s i u) hv

/-- Only local contact estimates remain after the interior bound. -/
theorem repair_error (h : PressureControl l μ a p s) (ha : Tendsto a l (𝓝[>] 0))
    (hs : TestedError l μ (fun i u => (s i u).reduced.lower - (p i u).lower))
    (h₁ : WingError l μ a p (fun i u => (s i u).reduced.first))
    (h₂ : WingError l μ a p (fun i u => (s i u).reduced.second))
    (h₃ : WingError l μ a p (fun i u => (s i u).reduced.third))
    (hf : TestedError l μ (fun i u => (s i u).reduced.exit - (p i u).outer)) :
    RepairError l μ a p (fun i u => (s i u).reduced) :=
  ⟨hs, h₁, h₂, h₃, hf, h.torque ha⟩

end PressureControl
end UniqueCFT.Geometry
end
