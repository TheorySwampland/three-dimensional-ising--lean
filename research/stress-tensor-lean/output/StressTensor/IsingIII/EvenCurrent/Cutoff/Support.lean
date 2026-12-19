module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
public import StressTensor.IsingIII.EvenCurrent.Cutoff.Frame
import UniqueCFT.Conformal.Deformation.Basic
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scalar cutoff transported by the inverse special conformal map.
The transported support stays in the closed ball of Euclidean radius
three eighths. It has a positive gap from the moving pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology ContDiff

variable {χ : RealTest} {b x y : Point 2}

private theorem denom_positive (hb : ‖b‖ ≤ 1 / 16) (hx : radius x ≤ 1) :
    0 < specialDenom b x :=
  Deformation.denom_pos ((norm_le_euclidean_radius _).trans hx) (by rwa [mul_one])

private theorem image_bound (hb : ‖b‖ ≤ 1 / 16) {s : ℝ} (hs : s ≤ 1) (hx : radius x ≤ s) :
    radius (specialMap b x) ^ 2 ≤ s ^ 2 * 2 := by
  have hx' : ‖x‖ ≤ 1 := (norm_le_euclidean_radius _).trans (hx.trans hs)
  have hd : |(specialDenom b x)⁻¹| ≤ 2 :=
    Deformation.inv_denom_le hx' (by rwa [mul_one])
  have hp : 0 ≤ radius x := (norm_nonneg _).trans (norm_le_euclidean_radius _)
  rw [radius_sq, sqLength_specialMap (denom_positive hb (hx.trans hs)), ← radius_sq,
    div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_left₀ hp hx 2) ((le_abs_self _).trans hd)
    (inv_pos.mpr (denom_positive hb (hx.trans hs))).le (sq_nonneg _)

private def pullValue (χ : RealTest) (b y : Point 2) : ℝ :=
  if 0 < specialDenom (-b) y then χ (specialMap (-b) y) else 0

private theorem pull_regular (χ : RealTest) (hy : 0 < specialDenom (-b) y) :
    pullValue χ b =ᶠ[𝓝 y] ⇑χ ∘ specialMap (-b) := by
  filter_upwards [((denom_continuous (-b)).tendsto y).eventually (lt_mem_nhds hy)] with z hz
  exact ite_eq_left hz

private theorem pull_support (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16)
    (hy : pullValue χ b y ≠ 0) : radius y ≤ 3 / 8 := by
  have hd : 0 < specialDenom (-b) y := by
    by_contra h
    exact hy (ite_eq_right h)
  have hx : radius (specialMap (-b) y) < 1 / 4 := by
    by_contra! hn
    exact hy ((pull_regular χ hd).self_of_nhds.trans (hχ.zero _ hn).self_of_nhds)
  have he := specialMap_neg_specialMap hd
  rw [neg_neg] at he
  have hq := image_bound hb (by norm_num : (1 / 4 : ℝ) ≤ 1) hx.le
  rw [he] at hq
  exact le_of_sq_le_sq (hq.trans (by norm_num)) (by norm_num)

private theorem pull_zero (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16) (hy : 3 / 8 < radius y) :
    pullValue χ b =ᶠ[𝓝 y] fun _ => 0 := by
  have hc : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  filter_upwards [(hc.tendsto y).eventually (lt_mem_nhds hy)] with z hz
  exact by_contra fun hn => not_le.mpr hz (pull_support hχ hb hn)

private theorem pull_pole (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16)
    (hy : specialDenom (-b) y ≤ 0) : pullValue χ b =ᶠ[𝓝 y] fun _ => 0 := by
  apply pull_zero hχ hb
  have h : 1 < radius y :=
    lt_of_not_ge fun hn => not_lt.mpr hy (denom_positive (by rwa [norm_neg]) hn)
  exact lt_trans (by norm_num) h

private theorem pull_one (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16) (hy : radius y ≤ 1 / 16) :
    pullValue χ b =ᶠ[𝓝 y] fun _ => 1 := by
  have hb' : ‖-b‖ ≤ 1 / 16 := by rwa [norm_neg]
  have hd := denom_positive hb' (hy.trans (by norm_num))
  have hq := image_bound hb' (by norm_num : (1 / 16 : ℝ) ≤ 1) hy
  have hr : radius (specialMap (-b) y) ≤ 1 / 8 :=
    le_of_sq_le_sq (hq.trans (by norm_num)) (by norm_num)
  exact (pull_regular χ hd).trans
    ((hχ.one _ hr).comp_tendsto (hasFDerivAt_specialMap hd).continuousAt.tendsto)

private theorem pull_smooth (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16) :
    ContDiff ℝ ∞ (pullValue χ b) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  rcases lt_or_ge 0 (specialDenom (-b) y) with hy | hy
  · have hd : ContDiffAt ℝ ∞ (specialDenom (-b)) y := by
      unfold specialDenom sqLength dotProduct
      fun_prop
    have hs : ContDiffAt ℝ ∞ (specialMap (-b)) y := by
      unfold specialMap
      exact (hd.inv hy.ne').smul (by unfold sqLength dotProduct; fun_prop)
    exact ((χ.smooth ⊤).contDiffAt.comp y hs).congr_of_eventuallyEq (pull_regular χ hy)
  exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (pull_pole hχ hb hy)

/-- The pulled test is smooth on the whole space, including at the
inverse pole, and has a fixed inner and outer region of constancy. -/
theorem pull_test (hχ : Cutoff χ) (hb : ‖b‖ ≤ 1 / 16) :
    ∃ ψ : RealTest, HasCompactSupport ⇑ψ ∧
      (∀ x, 0 < specialDenom b x → ψ (specialMap b x) = χ x) ∧
      (∀ y, radius y ≤ 1 / 16 → ⇑ψ =ᶠ[𝓝 y] fun _ => 1) ∧
      (∀ y, 3 / 8 < radius y → ⇑ψ =ᶠ[𝓝 y] fun _ => 0) ∧
      (∀ y, specialDenom (-b) y ≤ 0 → ⇑ψ =ᶠ[𝓝 y] fun _ => 0) := by
  have hs : HasCompactSupport (pullValue χ b) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Point 2) (3 / 8)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidean_radius z).trans (pull_support hχ hb hz)
  refine ⟨hs.toSchwartzMap (pull_smooth hχ hb), hs, ?_, fun _ => pull_one hχ hb,
    fun _ => pull_zero hχ hb, fun _ => pull_pole hχ hb⟩
  intro z hz
  change pullValue χ b (specialMap b z) = χ z
  rw [pullValue, specialDenom_neg_specialMap hz, ite_eq_left (inv_pos.mpr hz),
    specialMap_neg_specialMap hz]

end StressTensor.IsingIII.EvenCurrent
end
