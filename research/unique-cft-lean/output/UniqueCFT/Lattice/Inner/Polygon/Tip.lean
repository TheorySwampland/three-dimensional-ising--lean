module

public import UniqueCFT.Lattice.Inner.Polygon.Average
public import UniqueCFT.Selection.Inner.Polygon.Moment

/-! The geometric input for the polygon argument. Only the average
residual charge in the short tips is used here. Its right-hand side is
defined on the actual time-smoothed plane law, with the normalized
power moment of all positive front lengths up to one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

/-- Smoothed unit-mask derivative, as a function of the relative length. -/
def straightDerivative (ν : CriticalState) (α t : ℝ) :=
  residualMean ν α (fun _ => 1) t

/-- Normalized short-length moment of the time-smoothed derivative. -/
def polygonMoment (ν : CriticalState) (α γ t : ℝ) :=
  slopeMoment γ (straightDerivative ν α t)

/-- Geometric comparison for a polygon with twice n sides. It is
required only above a fixed order and for a small fraction ρ of the
outer angle. This is the separate small-tip input, not an output of
the scalar moment estimate. -/
def PolygonTip (ν : CriticalState) (α p γ A K ρ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, n₀ ≤ n → v ^ (-(8:ℝ)) ≤ (n:ℝ) →
    ∀ σ ∈ Ioo (0:ℝ) (ρ/n), ∀ t,
      residualMean ν α (tipWeight σ) t v ≤
      K * ((n:ℝ) ^ (-(1/2:ℝ)) + σ * (n:ℝ) ^ A) *
        (1 + polygonMoment ν α γ t + baseReading ν α p t)

variable (ν : CriticalState) {α γ p v σ : ℝ}

theorem straightDerivative_nonneg (hα : 0 < α) (t : ℝ) (v : ℝ) (hv : 0 < v) :
    0 ≤ straightDerivative ν α t v :=
  residualMean_nonneg ν hα unitTest hv.le t

theorem polygonMoment_nonneg (hα : 0 < α) (hγ : 0 < γ) (t : ℝ) :
    0 ≤ polygonMoment ν α γ t :=
  slopeMoment_nonneg hγ (straightDerivative_nonneg ν hα t)

theorem baseReading_nonneg (hα : 0 < α) (p t : ℝ) :
    0 ≤ baseReading ν α p t :=
  (horizontal_angle (powerTest p)).reading_nonneg ν hα t

theorem polygonMoment_integrable (hα : 0 < α) (hγ : 0 < γ) (t : ℝ) :
    IntegrableOn (fun v => γ * v ^ (γ-1) * straightDerivative ν α t v) (Ioc 0 1) :=
  integrable_moment hγ (measurable_residualMean ν α unitTest t) fun _ hv =>
    ⟨straightDerivative_nonneg ν hα t _ hv.1, residualMean_le ν hα unitTest hv.1.le t⟩

theorem straightDerivative_split (hα : 0 < α) (hp : 0 ≤ p)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hv : 0 ≤ v) (t : ℝ) :
    straightDerivative ν α t v ≤ residualMean ν α (tipWeight σ) t v +
      σ ^ (-p) * baseReading ν α p t := by
  refine (residualMean_compare ν hα unitTest (tipTest σ) (powerTest p)
    (fun _ hx => unit_le_tip_add_power hp hσ hσ' hx.1.le) hv t).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (residualMean_le ν hα (powerTest p) hv t) (rpow_nonneg hσ.le _)) _

end UniqueCFT.Selection.FiniteArm
end
