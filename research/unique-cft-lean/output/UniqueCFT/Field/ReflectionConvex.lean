module

public import UniqueCFT.Analysis.RadialAverage
public import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convexity for continuous positive Hankel kernels on the positive axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set

variable {F : ℝ → ℝ}

/-- Two insertions of opposite weight give midpoint convexity. -/
theorem HankelPositive.midpoint (hf : HankelPositive F) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : 2 * F ((s + t) / 2) ≤ F s + F t := by
  have hr : ∀ i, 0 < (![s / 2, t / 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact half_pos hs
    · exact half_pos ht
  have h := hf 2 _ ![1, -1] hr
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_halves, ← add_div s t, ← add_div t s, add_comm t s] at h
  linarith

/-- A continuous function with nonpositive endpoint values and the midpoint
inequality on the unit interval has no positive interior maximum. -/
private theorem midpoint_max {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (h₀ : g 0 ≤ 0) (h₁ : g 1 ≤ 0)
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 2 * g ((u + v) / 2) ≤ g u + g v)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : g r ≤ 0 := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hc
  refine (hmax hr).trans ?_
  have hq₀ := hq.1
  have hq₁ := hq.2
  obtain ⟨u, hu, v, hv, hzero, he⟩ :
      ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, g v ≤ 0 ∧ (u + v) / 2 = q := by
    rcases le_total (2 * q) 1 with h | h
    · exact ⟨2 * q, ⟨by linarith, h⟩, 0, ⟨le_rfl, zero_le_one⟩, h₀, by ring⟩
    · exact ⟨2 * q - 1, ⟨by linarith, by linarith⟩, 1, ⟨zero_le_one, le_rfl⟩, h₁, by ring⟩
  have h := hm u hu v hv
  rw [he] at h
  have huq : g u ≤ g q := hmax hu
  linarith only [h, hzero, huq]

/-- Continuity turns the two-insertion inequality into convexity on the
open positive half-line, without any assumption at the origin. -/
theorem HankelPositive.convex (hf : HankelPositive F) (hc : ContinuousOn F (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) F := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  let L (s t u : ℝ) := u * s + (1 - u) * t
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < L x y u :=
    convex_Ioi (𝕜 := ℝ) (0 : ℝ) hx hy hu.1 (sub_nonneg.mpr hu.2) (by ring)
  let g (u : ℝ) := F (L x y u) - L (F x) (F y) u
  have hl (s t : ℝ) : Continuous (L s t) :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hg : ContinuousOn g (Icc 0 1) :=
    (hc.comp (hl x y).continuousOn fun u hu => hp u hu).sub (hl _ _).continuousOn
  have hm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      2 * g ((u + v) / 2) ≤ g u + g v := by
    have he (s t : ℝ) : L s t ((u + v) / 2) = (L s t u + L s t v) / 2 := by
      unfold L
      ring
    unfold g
    rw [he, he]
    linarith only [hf.midpoint (hp u hu) (hp v hv)]
  have hg' := midpoint_max hg (by simp [g, L]) (by simp [g, L]) hm
    (r := a) ⟨ha, by linarith⟩
  rw [show b = 1 - a by linarith]
  exact sub_nonpos.mp hg'

end UniqueCFT
end
