module

public import UniqueCFT.Analysis.Rigidity.Profile.Radial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Mesh choice for the external tail. A small positive power of
the distance absorbs the entire loss in normalization. Taking the
order of approximation sufficiently large recovers the desired decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {b m Q j : ℕ} {D ε R H t v : ℝ}

theorem remote_exponent (Q : ℕ) (he : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ (Q:ℝ) ≤ (m:ℝ)*(ε/2) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((Q:ℝ)/(ε/2))
  exact ⟨m,Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h,Nat.cast_zero] at hm
    exact (not_lt_of_ge (by positivity)) hm),((div_lt_iff₀ (by positivity)).mp hm).le⟩

theorem remote_mesh (hb : 2 ≤ b) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (ht : (max R (b:ℝ)*(b:ℝ))^m ≤ t) :
    ∃ n : ℕ, max R (b:ℝ) ≤ (b:ℝ)^n ∧ ((b:ℝ)^n)^m ≤ t ∧ t ≤ ((b:ℝ)^n)^(2*m) := by
  have hp := base_one hb
  have hs := hR.trans (le_max_left R (b:ℝ))
  have hw : 1 ≤ t := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hs hp.le)).trans ht
  obtain ⟨n,hn,hk⟩ := exists_nat_pow_near hw (one_lt_pow₀ hp (Nat.ne_of_gt hm))
  rw [pow_right_comm] at hn
  rw [pow_right_comm,pow_succ] at hk
  have hl : max R (b:ℝ) ≤ (b:ℝ)^n := by
    by_contra! h
    exact (not_lt_of_ge (ht.trans hk.le)) (pow_lt_pow_left₀
      (mul_lt_mul_of_pos_right h (base_pos hb)) (by positivity) (Nat.ne_of_gt hm))
  refine ⟨n,hl,hn,hk.le.trans ?_⟩
  rw [pow_mul,sq]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hl) (by positivity)) _

theorem remote_loss (hH : 1 ≤ H) (he : 0 < ε)
    (hm : (Q:ℝ) ≤ (m:ℝ)*(ε/2)) (ht : H^m ≤ t) :
    H^Q ≤ t^(ε/2) := by
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hH hm).trans ?_
  rw [Real.rpow_natCast_mul (zero_le_one.trans hH)]
  exact Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hH) _) ht (by positivity)

theorem remote_order (hH : 1 ≤ H) (ht : 1 ≤ t) (hu : t ≤ H^m) :
    t^j*t^D ≤ H^(m*(j+⌈D⌉₊)) := by
  rw [pow_mul,pow_add]
  refine mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans ht) hu _) ?_
    (by positivity) (by positivity)
  rw [←Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil D)).trans
    (Real.rpow_le_rpow (by positivity) hu (by positivity))

theorem remote_site {K : ℝ} (hH : 1 ≤ H) (hK : 0 ≤ K) (hD : 0 < D) (he : 0 < ε)
    (hm : (Q:ℝ) ≤ (m:ℝ)*(ε/2)) (ht : H^m ≤ t) (hv : t ≤ 2*v) :
    K*H^Q/v^(D+ε) ≤ K*2^(D+ε)/t^(D+ε/2) := by
  have ht' : 0 < t := zero_lt_one.trans_le ((one_le_pow₀ hH).trans ht)
  have hv' : 0 < v := by linarith only [ht',hv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (remote_loss hH he hm ht) hK) (by positivity)).trans ?_
  rw [mul_assoc,←Real.rpow_add ht',show ε/2+(D+ε/2) = D+ε by ring,
    mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hv'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le hv (by positivity)) hK

end UniqueCFT.Rigidity.Profile
end
