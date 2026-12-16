module

public import UniqueCFT.Lattice.Inner.Polygon.Loss
public import UniqueCFT.Selection.Inner.Polygon.Exponent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The geometric tip comparison suffices for both lattice inputs to
the finite-arm transport. In particular there is no time-dependent
choice of limiting field in the deduction of either estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open PolygonScale

/-- Uniform coefficient for a unit-length discarded angular reading. -/
def lossFactor (Q p γ A : ℝ) :=
  shortFactor Q p γ A + (1 + momentFactor Q p A)/2 +
    (2*Q) ^ (A+2) * shortFactor Q p γ A

variable {ν : CriticalState} {α p γ A K ρ Q C η : ℝ} {n₀ : ℕ}

theorem lossFactor_pos (p A : ℝ) (hQ : 0 < Q) (hγ : γ < 1) :
    0 < lossFactor Q p γ A := by
  have h₁ := shortFactor_pos p A hQ hγ
  have h₂ := momentFactor_pos p A hQ
  unfold lossFactor
  positivity

namespace PolygonTip

/-- The same scale absorbs the derivative moment and controls the
discarded mass of the transport-adjusted mask. -/
theorem loss (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (hc : Reserve p C η) :
    PolygonLoss ν α p C η (lossExponent A γ) (lossFactor Q p γ A) := by
  intro ε he t
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1, he.2.trans hc.small.le⟩
  let v := ε ^ splitExponent A
  have hv : v ∈ Ioc (0:ℝ) 1 := splitLength_mem hr.growth he'
  have hw := hq.width_pos hv A
  have h₁ := h.short_bound hr hq hv t
  have h₂ := h.tip_bound hr hq hv t
  have h₃ := h.unit_bound hr hq t
  have h₄ := hq.far_loss hr.growth hr.moment.le he'
  have ht : 0 ≤ shortFactor Q p γ A * (1 + baseReading ν α p t) :=
    mul_nonneg (shortFactor_pos p A hq.pos hr.short).le
      (add_nonneg zero_le_one (baseReading_nonneg ν hr.time p t))
  have heq : v ^ (1-γ) = ε ^ lossExponent A γ :=
    (rpow_mul he.1.le _ _).symm
  refine (unitLoss_split ν hr.time hc he hv hw t).trans ?_
  refine (add_le_add (add_le_add h₁ h₂)
    ((mul_le_mul_of_nonneg_left h₃ (div_pos he.1 hw).le).trans
      (mul_le_mul_of_nonneg_right h₄ ht))).trans_eq ?_
  rw [heq, lossFactor]
  ring

/-- Combined physical conclusion for the finite-arm argument. -/
theorem bounds (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  obtain ⟨Q, hq⟩ := exists_polygonScale K hr.fraction n₀
  exact ⟨_, _, _, shortFactor_pos p A hq.pos hr.short,
    lossExponent_pos hr.growth hr.short, lossFactor_pos p A hq.pos hr.short,
    h.mean hr hq, h.loss hr hq hc⟩

end PolygonTip

end UniqueCFT.Selection.FiniteArm
end
