module

public import UniqueCFT.Geometry.Roll.Slab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The length of each trajectory is proportional to its test weight.
A diagonal translation changes this length by a bounded relative amount,
including arbitrarily close to the boundary of the test support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Slab

open Real Set MeasureTheory Filter
open scoped NNReal

variable {w f : Pair → ℝ} {h κ B : ℝ} {L : ℝ≥0}

theorem shifted (hL : LipschitzWith L w) (hh : 0 ≤ h) (hk : h*L*|κ| < 1)
    (z : Pair) {s : ℝ} (hs : 0 ≤ s) :
    (s ≤ h / (1+h*L*|κ|) * w z → s ≤ h * w (z - move κ s)) ∧
    (s ≤ h * w (z - move κ s) → s ≤ h / (1-h*L*|κ|) * w z) := by
  have hd : dist z (z - move κ s) = |κ| * s := by
    rw [dist_eq_norm, sub_sub_cancel, Prod.norm_def]
    simp [move,abs_of_nonneg hs]
  have hb := hL.dist_le_mul z (z - move κ s)
  rw [Real.dist_eq, hd] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hm : 0 < 1+h*L*|κ| := by positivity
  have hn : 0 < 1-h*L*|κ| := sub_pos.mpr hk
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm, le_div_iff₀ hn]
  constructor
  · intro hi
    linarith only [hi,mul_le_mul_of_nonneg_left h₂ hh]
  · intro hi
    linarith only [hi,mul_le_mul_of_nonneg_left h₁ hh]

theorem translated_sample (hL : LipschitzWith L w) (hh : 0 ≤ h) (hk : h*L*|κ| < 1)
    (hn : ∀ z, 0 ≤ f z) (z : Pair) (s : ℝ) :
    sample w (h/(1+h*L*|κ|)) 0 f (z,s) ≤ sample w h κ f (z - move κ s,s) ∧
    sample w h κ f (z - move κ s,s) ≤ sample w (h/(1-h*L*|κ|)) 0 f (z,s) := by
  have hz : move 0 s = 0 := by ext <;> simp [move]
  simp only [sample,Set.indicator,block,mem_ofPred_eq,mem_Ioc,hz,add_zero,sub_add_cancel]
  by_cases hs : 0 < s
  · simp only [hs,true_and]
    obtain ⟨hl,hr⟩ := shifted hL hh hk z hs.le
    split_ifs <;> first | exact ⟨le_rfl,le_rfl⟩ |
      exact ⟨hn z,le_rfl⟩ | exact ⟨le_rfl,hn z⟩ | tauto
  · simp [hs]

theorem shear (hL : LipschitzWith L w) (hc : HasCompactSupport w) (hw : ∀ z, 0 ≤ w z)
    (hh : 0 ≤ h) (hk : h*L*|κ| < 1) (hf : Measurable f)
    (hn : ∀ z, 0 ≤ f z) (hb : ∀ z, |f z| ≤ B) :
    h/(1+h*L*|κ|) * (∫ z, w z * f z) ≤
      (∫ z, ∫ s in (0:ℝ)..(h*w z), f (z + move κ s)) ∧
    (∫ z, ∫ s in (0:ℝ)..(h*w z), f (z + move κ s)) ≤
      h/(1-h*L*|κ|) * (∫ z, w z * f z) := by
  have ha : 0 ≤ h/(1+h*L*|κ|) := by positivity
  have h' : 0 ≤ h/(1-h*L*|κ|) := div_nonneg hh (sub_nonneg.mpr hk.le)
  have ht := move_order hL.continuous hc ha hh h' hf hb (translated_sample hL hh hk hn)
  rw [stationary hL.continuous hc hw ha hf hb, stationary hL.continuous hc hw h' hf hb,
    integral_sample hL.continuous hc hw hh κ hf hb] at ht
  exact ht

end UniqueCFT.Geometry.Roll.Slab
end
