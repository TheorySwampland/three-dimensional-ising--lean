module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalize the velocity by the expansion rate at one outer chord.
All pairs at comparable orders then have a prescribed affine increment.
At orders past the cutoff the guaranteed slope is still positive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {r C T ε : ℝ} {p V : ι → E}

def Fits (r C T ε : ℝ) (d u : E) : Prop :=
  ‖u‖ ≤ C*‖d‖ ∧ (1-ε)*‖d‖^2 ≤ ⟪d,u⟫ ∧
    (Real.log ‖d‖ / Real.log r ≤ T-2*ε →
      ‖u-(Real.log ‖d‖/Real.log r) • d‖ ≤ 2*ε*‖d‖)

theorem fits (hV : Linked F C ε p V) (h : Prescribed T ε p V) (hT : 1 ≤ T)
    (hε : 0 < ε) (a b : ι × ι) (hr : ‖chord p b‖ = r)
    (hr' : r < 1) (hd : ‖chord p a‖ ≤ r) :
    Fits r C T ε (chord p a)
      ((rate (chord p b) (chord V b))⁻¹ • chord V a) := by
  let ka := rate (chord p a) (chord V a)
  let kb := rate (chord p b) (chord V b)
  let d := chord p a
  let u := chord V a
  have hp : 0 < kb := zero_lt_one.trans_le (hV.bounds b).1
  have hh : kb⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hV.bounds b).1
  have hu : ‖u‖ ≤ C*‖d‖ := (hV.pair a.1 a.2).2
  refine ⟨?_,?_⟩
  · exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]; exact hh)).trans hu)
  change (1-ε)*‖d‖^2 ≤ ⟪d,kb⁻¹ • u⟫ ∧ _
  by_cases hd' : d = 0
  · have hu' : u = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hd'] using hu)
      (norm_nonneg _))
    change _ ∧ (Real.log ‖d‖ / Real.log r ≤ T-2*ε →
      ‖kb⁻¹ • u - (Real.log ‖d‖ / Real.log r) • d‖ ≤ 2*ε*‖d‖)
    simp [hd',hu']
  have hpos := norm_pos_iff.mpr hd'
  have hrp := hpos.trans_le hd
  let x := Real.log ‖d‖ / Real.log r
  have hx : 1 ≤ x := (le_div_iff_of_neg (Real.log_neg hrp hr')).mpr
    (by rw [one_mul]; exact Real.log_le_log hpos hd)
  have hs : |min T x - min T (ka/kb)| ≤ ε := by
    have hm := h a b hpos (hrp.trans_eq hr.symm)
    rwa [hr] at hm
  have ha := abs_le.mp hs
  constructor
  · have hl : 1-ε ≤ ka/kb :=
      (sub_le_sub_right (le_min hT hx) ε).trans
        ((sub_le_comm.mp ha.2).trans (min_le_right T _))
    rw [real_inner_smul_right,← rate_mul,← mul_assoc,mul_comm kb⁻¹,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  change x ≤ T-2*ε → ‖kb⁻¹ • u - x • d‖ ≤ 2*ε*‖d‖
  intro hx'
  have hxt : x ≤ T := hx'.trans (sub_le_self _ (by positivity))
  rw [min_eq_right hxt] at hs
  have ht : ka/kb ≤ T := by
    by_contra! h₀
    rw [min_eq_left h₀.le] at hs
    rw [abs_sub_comm] at hs
    have hlo : T - ε ≤ x := sub_le_comm.mp (le_trans (le_abs_self _) hs)
    have hh' : ε < 2*ε := by rw [two_mul]; exact lt_add_of_pos_right _ hε
    exact (sub_lt_sub_left hh' T).not_ge (hlo.trans hx')
  rw [min_eq_right ht,abs_sub_comm] at hs
  have he : ‖kb⁻¹ • (u-ka • d)‖ ≤ ε * ‖d‖ :=
    (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]; exact hh)).trans (hV.error a))
  rw [smul_sub,smul_smul,mul_comm kb⁻¹,← div_eq_mul_inv] at he
  have he' : ‖(ka/kb) • d - x • d‖ ≤ ε * ‖d‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((ka/kb) • d) _).trans
    ((add_le_add he he').trans_eq (by rw [two_mul,add_mul]))

end UniqueCFT.Rigidity.Velocity.Power
end
