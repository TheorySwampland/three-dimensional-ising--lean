module

public import UniqueCFT.Selection.PotentialCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fixed inner angular band the far and near cap tests are
both bounded by the original aperture remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real

variable {ε β c θ p : ℝ}

theorem farCharge.band (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hb : β ∈ Icc (ε/2) ε) (hθ : 0 < θ) :
    farCharge c β 1 θ ≤ 2 / c^2 * capWeight p ε θ := by
  have hn := capWeight.nonneg p hε hθ
  have hβ := (half_pos hε).trans_le hb.1
  unfold farCharge
  split
  next he =>
    rw [mul_one]
    have he' : c * β ≤ θ := by simpa only [mul_one] using (farCharge.region hβ hc le_rfl).mp he
    rcases le_total θ ε with h | h
    · have hu : β / θ ≤ 1 / c := by
        rw [div_le_div_iff₀ hθ hc,one_mul,mul_comm]
        exact he'
      have hl : c/2 ≤ θ/ε := by
        rw [le_div_iff₀ hε, div_mul_eq_mul_div, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hb.1 hc.le).trans he'
      have hl' : c/2 ≤ capWeight p ε θ := by
        refine le_min ?_ ?_
        · exact hl.trans (Real.self_le_rpow_of_le_one (div_pos hθ hε).le
            ((div_le_one hε).mpr h) hp')
        · exact (show c/2 ≤ 1 by linarith only [hc']).trans ((one_le_div hθ).mpr h)
      exact hu.trans ((show (1:ℝ)/c = 2/c^2 * (c/2) by field_simp).le.trans
        (mul_le_mul_of_nonneg_left hl' (by positivity)))
    have hh := (div_le_one hθ).mpr h
    have hk : 1 ≤ 2 / c^2 := by
      rw [one_le_div (by positivity : 0 < c^2)]
      nlinarith only [hc,hc']
    rw [capWeight,min_eq_right (hh.trans (one_le_rpow ((one_le_div hε).mpr h) hp.le))]
    exact (div_le_div_of_nonneg_right hb.2 hθ.le).trans
      (le_mul_of_one_le_left (div_pos hε hθ).le hk)
  exact mul_nonneg (by positivity) hn

theorem capCharge.band (hp : 0 < p) (hp' : p ≤ 1/12) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : ε ∈ Ioc 0 1) (hb : β ∈ Icc (ε/2) ε) (hθ : 0 < θ) :
    capCharge c (1/12) β 1 θ ≤ (2 / c^2 + 1) * capWeight p ε θ := by
  have hn := nearCharge.bound hp hp' hε.1 hθ ((div_le_one hε.1).mpr hb.2)
  rw [nearCharge,mul_div_cancel₀ β hε.1.ne'] at hn
  rw [capCharge,add_mul,one_mul]
  apply add_le_add (farCharge.band hp (hp'.trans (by norm_num)) hc hc' hε.1 hb hθ)
  rw [nearCharge,mul_one]
  exact hn.trans (mul_le_of_le_one_left (capWeight.nonneg _ hε.1 hθ)
    (rpow_le_one hε.1.le hε.2 (by norm_num)))

end UniqueCFT.Selection
end
