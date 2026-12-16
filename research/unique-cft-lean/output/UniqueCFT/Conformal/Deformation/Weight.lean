module

public import UniqueCFT.Conformal.Deformation.Basic

/-! Uniform bounds on the magnetic weight for 0 ≤ Δ ≤ 1. The proof
uses only monotonicity and the upper bound t^Δ ≤ t for t ≥ 1. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R Δ : ℝ}

private theorem power_le_two {d : ℝ} (hd : 1 / 2 ≤ d) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    d ^ (-Δ) ≤ 2 := by
  have h : 0 < d := by linarith
  have ht : d⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    linarith
  rw [Real.rpow_neg h.le, ← Real.inv_rpow h.le]
  exact (Real.rpow_le_rpow (by positivity) ht hlo).trans
    (Real.rpow_le_self_of_one_le (by norm_num) hhi)

private theorem power_sub_le {d e : ℝ} (hd : 1 / 2 ≤ d) (he : 1 / 2 ≤ e)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    d ^ (-Δ) - e ^ (-Δ) ≤ 4 * |d - e| := by
  have hd' : 0 < d := by linarith
  have he' : 0 < e := by linarith
  rcases le_total e d with h | h
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos he' h (by linarith))).trans (by positivity)
  have h1 := (one_le_div hd').mpr h
  have h2 : (e / d) ^ Δ - 1 ≤ 2 * |d - e| := by
    apply (sub_le_sub (Real.rpow_le_self_of_one_le h1 hhi) (le_refl (1 : ℝ))).trans
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), div_sub_one hd'.ne',
      div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h)]
  have heq : d ^ (-Δ) - e ^ (-Δ) = ((e / d) ^ Δ - 1) * e ^ (-Δ) := by
    rw [Real.div_rpow he'.le hd'.le, Real.rpow_neg hd'.le, Real.rpow_neg he'.le]
    have := Real.rpow_pos_of_pos he' Δ
    have := Real.rpow_pos_of_pos hd' Δ
    field_simp
  rw [heq]
  exact (mul_le_mul h2 (power_le_two he hlo hhi) (by positivity) (by positivity)).trans_eq (by ring)

theorem weight_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    specialDenom b x ^ (-Δ) ≤ 2 :=
  power_le_two (denom_range hx hb).1 hlo hhi

theorem weight_pos (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (Δ : ℝ) :
    0 < specialDenom b x ^ (-Δ) :=
  Real.rpow_pos_of_pos (denom_pos hx hb) _

theorem weight_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (hc : ‖c‖ * R ≤ 1 / 16)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |specialDenom b x ^ (-Δ) - specialDenom c x ^ (-Δ)| ≤ 32 * R * ‖b - c‖ := by
  have hp := (denom_range hx hb).1
  have hq := (denom_range hx hc).1
  apply le_trans _ ((mul_le_mul_of_nonneg_left (denom_sub_le hx hb hc)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
  rw [abs_sub_le_iff]
  exact ⟨power_sub_le hp hq hlo hhi, by rw [abs_sub_comm]; exact power_sub_le hq hp hlo hhi⟩

theorem centered_weight_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) : centeredDenom z b x ^ (-Δ) ≤ 2 :=
  weight_le hx hb hlo hhi

theorem centered_weight_sub_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |centeredDenom z b x ^ (-Δ) - centeredDenom z c x ^ (-Δ)| ≤ 32 * R * ‖b - c‖ :=
  weight_sub_le hx hb hc hlo hhi

end UniqueCFT.Observation.Deformation
end
