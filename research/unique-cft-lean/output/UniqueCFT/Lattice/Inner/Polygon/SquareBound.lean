module

public import UniqueCFT.Lattice.Inner.Polygon.RectangleEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The polygon moment and mask-loss bounds from three inputs:
a comparison with the rounded square at fixed inradius, a finite
rectangular information estimate, and the common-arc comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon PolygonLabel

variable {ν : CriticalState} {n₀ n₁ : ℕ} {α p γ E D K A ρ C η : ℝ}

theorem square_of_finite (hf : FiniteRectangle (planeEntropy ν) D)
    (hD : 0 ≤ D) (hα : 0 < α) : SquareBudget ν α (2 * rectangleFactor α D) := by
  intro u hu
  let v := 4/3*u
  have hv : v ∈ Icc u (2*u) := by unfold v; constructor <;> linarith only [hu]
  have hu' : 1 ≤ u := by linarith only [hu]
  have hp := zero_lt_one.trans_le hu'
  have hq := hp.trans_le hv.1
  refine ⟨fun s => rectangleEnvelope ν D u s + rectangleEnvelope ν D v s,?_,?_⟩
  · intro s
    have h := planeStripEntropy ν
    have hs := square_increment h hf (planeStripRate_bounded ν) (exp_pos s)
      (mul_le_mul_of_nonneg_right hu (exp_pos s).le)
    rw [← mul_assoc] at hs
    have hh := add_le_add (rectangleCost_le ν hD hp s) (rectangleCost_le ν hD hq s)
    exact max_le (hs.trans hh) ((add_nonneg
      (rectangleCost_nonneg h hD (mul_pos hp (exp_pos s)))
      (rectangleCost_nonneg h hD (mul_pos hq (exp_pos s)))).trans hh)
  · intro t
    have h₁ := rectangleEnvelope_weighted ν hα D u t
    have h₂ := rectangleEnvelope_weighted ν hα D v t
    refine ⟨h₁.add h₂, ?_⟩
    rw [smooth_add h₁ h₂]
    refine (add_le_add
      (rectangleEnvelope_le ν hα hD hu' (show u ∈ Icc u (2*u) from ⟨le_rfl,
        by linarith only [hu]⟩) t)
      (rectangleEnvelope_le ν hα hD hu' hv t)).trans_eq ?_
    ring

theorem RadialBudget.bounds (he : RadialBudget ν α p γ E n₀)
    (hf : FiniteRectangle (planeEntropy ν) D) (hs : SeamBudget ν uniform α A K ρ n₁)
    (hr : PolygonRange α p γ A K ρ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hα : α ≤ 1/8) (hγ : γ ≤ 1/4) (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  have hh := mul_nonneg zero_le_two (rectangleFactor_nonneg α hD)
  exact (he.endpoint (square_of_finite hf hD hr.time) hr.time hr.moment hr.short.le hE hh).bounds
    hs hr (add_nonneg (add_nonneg hE hE) hh) hα hγ hρ hc


end UniqueCFT.Selection.FiniteArm
end
