module

public import UniqueCFT.Analysis.Rigidity.Velocity.Ratio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! At the zero limiting ratio, the logarithmic gap absorbs the full
rate bound. Choose the cut at that ratio only after the common upper
bound is available in the local chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology

variable {a b c d e ε C k t : ℝ}

def logSafe (C ε c t : ℝ) : Prop :=
  safeRatio C ε (Real.exp (-C / ε)) c t

theorem near_log_ratio (hε : 0 < ε) (c C : ℝ) :
    ∀ᶠ t in 𝓝 c, logSafe C ε c t :=
  near_ratio hε (Real.exp_pos _) c C

theorem log_ratio_bound (hε : 0 < ε) (he : 0 < e) (hd : 0 < d)
    (ha : a ∈ Icc (1:ℝ) C) (hb : b ∈ Icc (1:ℝ) C)
    (hs : Real.exp (-C / ε) * d ≤ e → a ≤ b + ε) :
    a ≤ b + ε + ε * max (Real.log d - Real.log e) 0 := by
  by_cases h : Real.exp (-C / ε) * d ≤ e
  · exact (hs h).trans (le_add_of_nonneg_right (mul_nonneg hε.le (le_max_right _ _)))
  have hu := Real.log_lt_log he (lt_of_not_ge h)
  rw [Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp] at hu
  have hv := (lt_div_iff₀ hε).mp (show Real.log e - Real.log d < -C / ε by
    linarith only [hu])
  have hw := mul_le_mul_of_nonneg_left
    (le_max_left (Real.log d - Real.log e) 0) hε.le
  linarith only [hv, hw, ha.2, hb.1, hε]

theorem compare_log_ratio (hε : 0 < ε) (he : 0 < e) (hl : e ≤ d)
    (hk : k ∈ Icc (1:ℝ) C) (ha : a ∈ Icc (1:ℝ) C) (hb : b ∈ Icc (1:ℝ) C)
    (hr : t*d = e) (ht : 0 < t) (hs : logSafe C ε c t) (hf : (a-b)*t = k*(t-c)) :
    a ≤ b + ε + ε * max (Real.log d - Real.log e) 0 ∧
    b ≤ a + ε + ε * max (Real.log e - Real.log d) 0 := by
  obtain ⟨h₁,_,h₂⟩ := compare_ratio hε he hl hk hr ht hs hf
  exact ⟨log_ratio_bound hε he (he.trans_le hl) ha hb h₂,
    h₁.trans (le_add_of_nonneg_right (mul_nonneg hε.le (le_max_right _ _)))⟩

end UniqueCFT.Rigidity.Velocity
end
