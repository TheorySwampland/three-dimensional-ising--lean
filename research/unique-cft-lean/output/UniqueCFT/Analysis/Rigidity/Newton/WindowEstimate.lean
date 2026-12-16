module

public import UniqueCFT.Analysis.Rigidity.Newton.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary estimates used on opposite sides of the angular
cutoff. All growth estimates keep the exponent of the distortion
equal to the degree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Window

open Set

variable {u w b c r s A C M K X Y η : ℝ} {k : ℕ}

theorem gap (hr : 0 < r) (u b : ℝ) : |u-r*b| = r*|u/r-b| := by
  rw [show u-r*b = r*(u/r-b) by rw [mul_sub,mul_div_cancel₀ _ hr.ne'],abs_mul,abs_of_pos hr]

theorem angle_mem (hr : 0 < r) (hu : |u| ≤ M*r) : u/r ∈ Icc (-M) M := by
  rw [mem_Icc,← abs_le,abs_div,abs_of_pos hr]
  exact (div_le_iff₀ hr).mpr hu

theorem angle_compare (hs : 0 < s) (hsr : s ≤ r)
    (h : |w-s*c| ≤ K*|u-r*b|) : |w/s-c| ≤ (K*r/s)*|u/r-b| := by
  rw [gap hs,gap (hs.trans_le hsr),← mul_assoc] at h
  rw [div_mul_eq_mul_div,le_div_iff₀' hs]
  exact h

theorem shrink (hs : 0 < s) (k : ℕ) (K r C X : ℝ) :
    s^k * (C*(K*r/s)^k*X) = C*K^k*(r^k*X) := by
  calc
    _ = C*(s*(K*r/s))^k*X := by rw [mul_pow]; ring
    _ = _ := by rw [mul_div_cancel₀ _ hs.ne',mul_pow]; ring

theorem edge_margin (hM : 1 ≤ M) (hη : 0 < η) (hs : 0 < s)
    (hw : M*s ≤ |w|) (hb : |b| ≤ M-η) :
    |w| ≤ M/η*|w-s*b| := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have he := abs_sub_abs_le_abs_sub w (s*b)
  rw [abs_mul,abs_of_pos hs] at he
  have hb' := mul_le_mul_of_nonneg_left hb hs.le
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_sub_left hb' _).trans he) hm.le
  have h₂ := mul_le_mul_of_nonneg_right hw ((abs_nonneg b).trans hb)
  rw [div_mul_eq_mul_div,le_div_iff₀ hη]
  linarith only [h₁,h₂]

theorem outer_compare (hk : 1 ≤ K) (hM : 1 ≤ M) (hs : 0 < s) (hsr : s ≤ r)
    (ha : 0 ≤ A) (hu : M*r ≤ |u|) (hx : |u|^k ≤ A*X)
    (hy : Y ≤ A*(max |w| s)^k) (hw : |w| ≤ K*|u|) :
    Y ≤ A*A*K^k*X := by
  have hK := zero_le_one.trans hk
  have h₁ : s ≤ K*|u| := hsr.trans ((le_mul_of_one_le_left
    (hs.le.trans hsr) hM).trans (hu.trans (le_mul_of_one_le_left (abs_nonneg _) hk)))
  refine hy.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (max_le hw h₁) k) ha).trans ?_)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (pow_nonneg hK _)) ha).trans_eq (by ring)

theorem outside_compare (hM : 1 ≤ M) (hs : 0 < s) (hη : 0 < η)
    (ha : 0 ≤ A) (hw : M*s ≤ |w|) (hb : |b| ≤ M-η)
    (hy : Y ≤ A*(max |w| s)^k) (he : |w-s*b|^k ≤ K^k*(C*X)) :
    Y ≤ A*(M/η)^k*C*K^k*X := by
  have hm := zero_lt_one.trans_le hM
  rw [max_eq_left ((le_mul_of_one_le_left hs.le hM).trans hw)] at hy
  refine hy.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (edge_margin hM hη hs hw hb) k) ha).trans ?_)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (M/η)^k)) ha).trans_eq (by ring)

end UniqueCFT.Rigidity.Newton.Window
end
