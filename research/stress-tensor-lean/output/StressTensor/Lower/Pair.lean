module

public import StressTensor.Lower.Velocity
public import StressTensor.Ward.Projection
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Two positive probes separated by twenty radii and the exact
magnetic variation for a velocity translating the first probe alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def far (R : ℝ) : Point 2 := Pi.single 0 (20 * R)

structure Probe (x : Point 2) (R : ℝ) (f : RealTest) : Prop where
  compact : HasCompactSupport (f : Point 2 → ℝ)
  nonneg : ∀ y, 0 ≤ f y
  center : f x ≠ 0
  support : ∀ y ∈ tsupport (f : Point 2 → ℝ), ‖y - x‖ ≤ R / 10

theorem exists_probe (x : Point 2) {R : ℝ} (hR : 0 < R) :
    ∃ f : RealTest, Probe x R f ∧ (∫ y, f y) = 1 := by
  let b : ContDiffBump x := ⟨R / 20, R / 10, by positivity, by linarith⟩
  let f : RealTest :=
    b.hasCompactSupport_normed.toSchwartzMap (b.contDiff_normed (μ := volume))
  refine ⟨f, ⟨b.hasCompactSupport_normed, b.nonneg_normed, ?_, ?_⟩, b.integral_normed⟩
  · change x ∈ Function.support (b.normed volume)
    rw [b.support_normed_eq]
    exact mem_ball_self b.rOut_pos
  · intro y hy
    change y ∈ tsupport (b.normed volume) at hy
    rw [b.tsupport_normed_eq, mem_closedBall, dist_eq_norm] at hy
    exact hy

variable {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}

structure Pair (R : ℝ) (f g : RealTest) : Prop where
  positive : 0 < R
  left : Probe 0 R f
  right : Probe (far R) R g

theorem exists_pair (hR : 0 < R) :
    ∃ f g : RealTest, Pair R f g ∧ (∫ y, f y) = 1 ∧ (∫ y, g y) = 1 := by
  obtain ⟨a, ha, ha'⟩ := exists_probe 0 hR
  obtain ⟨b, hb, hb'⟩ := exists_probe (far R) hR
  exact ⟨a, b, ⟨hR, ha, hb⟩, ha', hb'⟩

namespace Pair

variable (h : Pair R f g)
include h

theorem compact : IsCompactFamily ![f, g] := by
  intro i
  fin_cases i
  · exact h.left.compact
  · exact h.right.compact

theorem near {x : Point 2} (hx : x ∈ tsupport (f : Point 2 → ℝ)) : ‖x‖ ≤ R / 10 := by
  simpa only [sub_zero] using h.left.support _ hx

theorem distant {y : Point 2} (hy : y ∈ tsupport (g : Point 2 → ℝ)) :
    20 * R - R / 10 ≤ y 0 := by
  have hd := (norm_le_pi_norm (y - far R) 0).trans (h.right.support _ hy)
  rw [Real.norm_eq_abs, Pi.sub_apply, far, Pi.single_eq_same] at hd
  linarith only [(abs_le.mp hd).1]

theorem ordered {x y : Point 2} (hx : x ∈ tsupport (f : Point 2 → ℝ))
    (hy : y ∈ tsupport (g : Point 2 → ℝ)) : x 0 < y 0 := by
  have hu := (norm_le_pi_norm x 0).trans (h.near hx)
  rw [Real.norm_eq_abs] at hu
  linarith only [(abs_le.mp hu).2, h.distant hy, h.positive]

theorem apart {x y : Point 2} (hx : x ∈ tsupport (f : Point 2 → ℝ))
    (hy : y ∈ tsupport (g : Point 2 → ℝ)) : x ≠ y :=
  fun e => (h.ordered hx hy).ne (congrFun e 0)

theorem outer {y : Point 2} (hy : y ∈ tsupport (g : Point 2 → ℝ)) : 19 * R < ‖y‖ := by
  have hu := norm_le_pi_norm y 0
  rw [Real.norm_eq_abs] at hu
  linarith only [h.distant hy, h.positive, le_abs_self (y 0), hu]

theorem separated (hv : Velocity R v) {x : Point 2} (hx : x ∈ tsupport (strain v))
    (i : Fin 2) (y : Point 2) (hy : y ∈ tsupport (![f,g] i : Point 2 → ℝ)) :
    2 * R < ‖y - x‖ := by
  obtain ⟨hu, hw⟩ := hv.ring hx
  fin_cases i
  · linarith only [h.near hy, hu, h.positive, norm_sub_norm_le y x, norm_sub_norm_le x y,
      norm_sub_rev x y]
  · linarith only [h.outer hy, hw, h.positive, norm_sub_norm_le y x]

omit h in
private theorem zero_multiplier (u : RealTest) :
    SchwartzMap.smulLeftCLM ℝ (0 : RealTest) u = 0 := by
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (0 : RealTest).hasTemperateGrowth]
  simp

private theorem first (hv : Velocity R v) (w : ℝ) :
    wardTest w v f = -partialTest 0 f := by
  have he (i : Fin 3) : SchwartzMap.smulLeftCLM ℝ (v i) f = (axis i) • f := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (v i).hasTemperateGrowth,
      smul_apply]
    by_cases hh : f x = 0
    · rw [hh, smul_zero, smul_zero]
    rw [hv.inner x (by linarith only [h.near (subset_tsupport _ hh), h.positive])]
  rw [wardTest, hv.solenoidal, zero_multiplier]
  simp only [he]
  simp [divergence, axis, partialTest]

private theorem second (hv : Velocity R v) (w : ℝ) :
    wardTest w v g = 0 := by
  have he (i : Fin 3) : SchwartzMap.smulLeftCLM ℝ (v i) g = 0 := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (v i).hasTemperateGrowth]
    by_cases hh : g y = 0
    · simp [hh]
    rw [hv.outer y (by linarith only [h.outer (subset_tsupport _ hh), h.positive])]
    simp
  rw [wardTest, hv.solenoidal, zero_multiplier]
  simp only [he]
  simp [divergence, partialTest]

/-- The gain drops out identically and the velocity translates only the
near test, so the Ward sum contains a single longitudinal derivative. -/
theorem response (hv : Velocity R v) (μ : FieldLaw) (w : ℝ) :
    Ward.response μ w v ![f, g] = mixedMoment μ ![-partialTest 0 f, g] := by
  have h0 : Function.update ![f, g] 0 (wardTest w v (![f, g] 0)) = ![-partialTest 0 f, g] := by
    funext i
    fin_cases i <;> simp [h.first hv]
  have h1 : Function.update ![f, g] 1 (wardTest w v (![f, g] 1)) = ![f, 0] := by
    funext i
    fin_cases i <;> simp [h.second hv]
  rw [Ward.response, Fin.sum_univ_two, h0, h1]
  simp [mixedMoment, Fin.prod_univ_two]

end Pair
end StressTensor.Lower
end
