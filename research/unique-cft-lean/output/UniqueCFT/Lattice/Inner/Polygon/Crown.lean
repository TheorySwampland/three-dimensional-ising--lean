module

public import UniqueCFT.Lattice.Inner.Polygon.Conclusion
public import UniqueCFT.Lattice.Inner.Polygon.Witness
public import UniqueCFT.Selection.Inner.Polygon.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! It suffices to estimate two actual averaged root costs on an arc
shared with the short tube. The leading-edge estimate is charged to
the normalized moment; the comparison with the short tube requires
only the full unit-arm cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

/-- Small-angle geometric input. No tail or transport estimates are
included here. The same family must satisfy the two root comparisons
for all observation times. -/
def CrownBounds (ν : CriticalState) (α p γ A K ρ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, n₀ ≤ n → v ^ (-(8:ℝ)) ≤ (n:ℝ) →
    ∃ T : CapTrial v, ∀ t,
      Integrable (T.edge ν (ρ/n) t) (T.law α) ∧
      Integrable (T.seam ν (ρ/n) t) (T.law α) ∧
      (∫ p, T.edge ν (ρ/n) t p ∂T.law α) ≤
        K * (n:ℝ) ^ (-(1/2:ℝ)) * (1 + polygonMoment ν α γ t + baseReading ν α p t) ∧
      (∫ p, T.seam ν (ρ/n) t p ∂T.law α) ≤
        K * (n:ℝ) ^ A * (1 + armReading ν α 1 t)

variable {ν : CriticalState} {α p γ A K ρ C η : ℝ} {n₀ : ℕ}

theorem armReading_one_le_moment (ν : CriticalState) (hα : 0 < α)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (t : ℝ) :
    armReading ν α 1 t ≤ polygonMoment ν α γ t := by
  rw [armReading_eq ν hα zero_le_one, div_one]
  exact integral_le_slopeMoment hγ hγ'
    (residualMean_antitone ν hα unitTest t)
    (integrable_residualMean ν hα unitTest t 1)
    (polygonMoment_integrable ν hα hγ t)

theorem CrownBounds.tip (h : CrownBounds ν α p γ A K ρ n₀)
    (hα : 0 < α) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hK : 0 ≤ K) (hρ : ρ ≤ π/2) : PolygonTip ν α p γ A (2*K) ρ n₀ := by
  intro v hv n hn hl σ hσ t
  obtain ⟨T,hT⟩ := h v hv n hn hl
  obtain ⟨hi,hj,he,hs⟩ := hT t
  have hn' : 1 ≤ (n:ℝ) := by
    refine le_trans ?_ hl
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by norm_num : -(8:ℝ) ≤ 0)
  have hu : ρ / n ≤ π/2 := (div_le_iff₀ (zero_lt_one.trans_le hn')).mpr
    (hρ.trans (le_mul_of_one_le_right (half_pos pi_pos).le hn'))
  have hx := armReading_one_le_moment ν hα hγ hγ' t
  have hz := baseReading_nonneg ν hα p t
  have hC := mul_le_mul_of_nonneg_left
    (show 1 + armReading ν α 1 t ≤ 1 + polygonMoment ν α γ t + baseReading ν α p t
      by linarith only [hx,hz])
    (mul_nonneg hK (rpow_nonneg (Nat.cast_nonneg n) A))
  refine (T.tip_le ν hα hv.1.le hσ.1.le hσ.2.le hu t hi hj).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two)
    (mul_le_mul_of_nonneg_left (hs.trans hC) (mul_nonneg zero_le_two hσ.1.le))).trans_eq ?_
  ring

theorem CrownBounds.bounds (h : CrownBounds ν α p γ A K ρ n₀)
    (hr : PolygonRange α p γ A K ρ) (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L :=
  (h.tip hr.time hr.moment hr.short.le hr.constant hρ).bounds
    {hr with constant := mul_nonneg zero_le_two hr.constant} hc

end UniqueCFT.Selection.FiniteArm
end
