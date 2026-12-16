module

public import UniqueCFT.Model.Contact
public import UniqueCFT.Selection.Kernel.Budget
public import UniqueCFT.Selection.Kernel.RadiusSeries
public import UniqueCFT.Selection.Kernel.Radius

/-! Bounds for the cap construction on the single selected trajectory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Selection Selection.FiniteArm Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}

/-- The value at exceptional infinite readings is immaterial. -/
def envelopeCost (ν : CriticalState) (t : ℕ → ℝ) (s : ℝ) :=
  (contactEnvelope ν t s).toReal

theorem BalancedTangent.budget (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) :
    Budget α y (envelopeCost ν t) :=
  timeMeasure.budget hα h.nonnegative (contactEnvelope_measurable ν t) (h.fatou hα)

theorem BalancedTangent.quadruple (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) :
    Budget α ((1 - tailRatio (2*α))⁻¹ * y) (radiusSeries (envelopeCost ν t)) :=
  ((h.budget hα).radius_series ha).2

/-- The cost of discarding the remote end tends to zero for almost
every physical starting radius. The finite readings and the convergent
series are available on one common set. -/
theorem BalancedTangent.radii (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      contactEnvelope ν t (log r) ≠ ⊤ ∧
      (Summable fun j => radiusTerm (envelopeCost ν t) j (log r)) ∧
      Tendsto (fun n => ∑' j, radiusTerm (envelopeCost ν t) (j + n) (log r))
        atTop (𝓝 0) := by
  apply ae_exp_iff.mp
  filter_upwards [h.envelope_finite hα, ((h.budget hα).radius_series ha).1,
    (h.budget hα).radius_tail ha] with s hf hs ht
  rw [log_exp]
  exact ⟨hf, hs, ht⟩

end UniqueCFT
end
