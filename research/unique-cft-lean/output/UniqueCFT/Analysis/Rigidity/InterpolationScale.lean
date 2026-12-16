module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the truncation level from the distance between the inputs.
The decay of the value error and growth of the second order estimate
allow a common geometric ratio strictly between their thresholds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter
open scoped Topology

variable {B ρ w ε : ℝ}

theorem decay_shifted {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+2)^m * r^j) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one m hr.le hr').comp
    (tendsto_add_atTop_nat 2)).div_const (r^2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,pow_add]
  rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

theorem interpolation_scale (hB : 0 ≤ B) (hr : 0 < ρ) (hw : 1 ≤ w) (hp : ρ*w < 1)
    (m N : ℕ) (he : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d < δ → ∃ j ≥ N,
      B*ρ^j ≤ ε*d ∧ B*((j:ℝ)+2)^m*w^j*d^2 ≤ ε*d := by
  have hw' := zero_lt_one.trans_le hw
  obtain ⟨β,h₁,h₂⟩ := exists_between ((lt_div_iff₀ hw').mpr hp)
  have hβ := hr.trans h₁
  have hb : β < 1 := h₂.trans_le (div_le_self zero_le_one hw)
  have hs : w * β < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hw').mp h₂
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hβ.le)
    ((div_lt_one hβ).mpr h₁)).const_mul B
  have hv := (decay_shifted (mul_pos hw' hβ) hs m).const_mul B
  rw [mul_zero] at hu hv
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((hu.eventually_le_const (mul_pos he hβ)).and (hv.eventually_le_const he)))
  refine ⟨β^J,pow_pos hβ _,fun d hd hd' => ?_⟩
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hd
    (hd'.le.trans (pow_le_one₀ hβ.le hb.le)) hβ hb
  have hj : J ≤ j := by
    by_contra! h
    exact hlo.not_ge (hd'.le.trans (pow_le_pow_of_le_one hβ.le hb.le h))
  obtain ⟨hn,ha,hb'⟩ := hJ j hj
  refine ⟨j,hn,?_,?_⟩
  · rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hβ _)] at ha
    rw [pow_succ] at hlo
    exact ha.trans (by simpa only [mul_assoc,mul_comm β] using mul_le_mul_of_nonneg_left hlo.le he.le)
  have hh : B*((j:ℝ)+2)^m*w^j*d ≤ ε := by
    refine (mul_le_mul_of_nonneg_left hhi (by positivity :
      0 ≤ B*((j:ℝ)+2)^m*w^j)).trans ?_
    simpa only [mul_pow,mul_assoc] using hb'
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hd.le

end UniqueCFT.Rigidity
end
