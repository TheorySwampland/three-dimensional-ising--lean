module

public import UniqueCFT.Conformal.Pressure.Cost.Limit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One-sided averages of a unitary flow and their boundary energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)}

/-- Real-time averaging from the right. -/
def average (U : Flow (Motion H)) (r : ℝ) (v : H) : H :=
  r⁻¹ • ∫ t in (0 : ℝ)..r, U t v

/-- Scalar energy of the one-sided average, in terms of the real orbit alone. -/
def rightEnergy (U : Flow (Motion H)) (r : ℝ) (v : H) : ℝ :=
  2 / r^2 * ∫ t in (0 : ℝ)..r, (⟪v,U t v⟫_ℂ).im

theorem continuous_orbit (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (v : H) :
    Continuous (fun t => U t v) := by
  simp_rw [← h]
  exact (A.upper v).cont.comp_continuous Complex.continuous_ofReal (fun _ => by simp)

theorem mul_average {r : ℝ} (hr : 0 < r) (v : H) :
    r • average U r v = ∫ t in (0 : ℝ)..r, U t v :=
  smul_inv_smul₀ hr.ne' _

end UniqueCFT.Entropy.Pressure
end
