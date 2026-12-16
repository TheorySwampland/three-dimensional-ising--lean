module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a long edge the fractional expense pays both new endpoint
charges and the full absolute work. The radius is uniform over all
residuals and forms satisfying the same two pointwise bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric
open scoped Topology

variable {β ε K M x y A d : ℝ}

private theorem cap_sum_le (hβ : 0 < β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(1+β) + y^(1+β) ≤ (x+y) * (x+y)^β := by
  rw [Real.rpow_add_of_nonneg hx zero_le_one hβ.le,
    Real.rpow_add_of_nonneg hy zero_le_one hβ.le,Real.rpow_one,Real.rpow_one,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) hβ.le) hx)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) hβ.le) hy)

private theorem long_fee (hβ : β ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (hA : A ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (hl : A ≤ M*d) (hs : (K+M) * A^(β/2) * M ≤ ε) :
    K*A*d + A*A^β ≤ ε*(A+A^(β/4)*d^(β/4))*d := by
  have hp := zero_le_one.trans hM
  have hb : 0 ≤ β/4 := div_nonneg hβ.1.le (by norm_num)
  have he : A^(β/2) ≤ M*(A^(β/4)*d^(β/4)) := by
    rw [show β/2 = β/4+β/4 by ring,Real.rpow_add_of_nonneg hA.1 hb hb]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.1 hl hb)
      (Real.rpow_nonneg hA.1 _)).trans ?_
    rw [Real.mul_rpow hp hd,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hM (by linarith only [hβ.2]))
      (mul_nonneg (Real.rpow_nonneg hA.1 _) (Real.rpow_nonneg hd _))
  calc
    _ ≤ K * A^β * d + (M*d) * A^β := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one hA.1 hA.2 hβ.2.le) hK) hd)
      (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hA.1 _))
    _ = ((K+M)*A^(β/2))*A^(β/2)*d := by
      rw [mul_assoc (K+M),← Real.rpow_add_of_nonneg hA.1 (half_pos hβ.1).le (half_pos hβ.1).le,
        add_halves]
      ring
    _ ≤ ((K+M)*A^(β/2)) * (M*(A^(β/4)*d^(β/4))) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
        (mul_nonneg (add_nonneg hK hp) (Real.rpow_nonneg hA.1 _))) hd
    _ ≤ ε*(A+A^(β/4)*d^(β/4))*d := by
      rw [← mul_assoc ((K+M)*A^(β/2))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hs (le_add_of_nonneg_left hA.1)
        (mul_nonneg (Real.rpow_nonneg hA.1 _) (Real.rpow_nonneg hd _)) hε.le) hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem short_of_fee (hβ : β ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hK : 1 ≤ K) :
    ∃ r > (0:ℝ), ∀ {v : E → ℝ} {ω : Form E} {x y : E},
      v x ∈ Icc (0:ℝ) r → v y ∈ Icc (0:ℝ) r →
      ‖ω x‖ ≤ K*v x → ‖ω y‖ ≤ K*v y → |v x-v y| ≤ K*‖y-x‖ →
      fee β ε v x y < |edge ω x y| + cap β v x + cap β v y → short v 1 x y := by
  let M := K+2
  have hm : 1 ≤ M := by unfold M; linarith
  have hc := zero_le_one.trans hK
  have hh : ContinuousAt (fun t : ℝ => (K+M)*t^(β/2)*M) 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (half_pos hβ.1).le))).mul
      continuousAt_const
  obtain ⟨s,hs,hub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hh.eventually (gt_mem_nhds (show (K+M)*(0:ℝ)^(β/2)*M < ε by
      rw [Real.zero_rpow (half_pos hβ.1).ne',mul_zero,zero_mul]
      exact hε)))
  refine ⟨min s 1/2,half_pos (lt_min hs zero_lt_one),?_⟩
  intro v ω x y hx hy hx' hy' hxy hbad
  have hd := norm_nonneg (y-x)
  have hA := add_nonneg hx.1 hy.1
  have hm' : v x + v y ≤ min s 1 := by linarith only [hx.2,hy.2]
  have hs' : v x + v y ∈ closedBall (0:ℝ) s := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg hA]
    exact hm'.trans (min_le_left _ _)
  have he := edge_le ω
    (hx'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy.1) hc))
    (hy'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx.1) hc))
  by_contra h
  have ht : min (v x) (v y) ≤ ‖y-x‖ := by
    by_contra! ht
    have hp := hd.trans_lt ht
    exact h ⟨hp.trans_le (min_le_left _ _),hp.trans_le (min_le_right _ _),
      by rw [one_mul]; exact ht.le⟩
  have hl : v x + v y ≤ M*‖y-x‖ := by
    unfold M
    rcases le_total (v x) (v y) with h|h
    · rw [min_eq_left h] at ht
      linarith only [ht,(abs_le.mp hxy).1]
    rw [min_eq_right h] at ht
    linarith only [ht,(abs_le.mp hxy).2]
  apply hbad.not_ge
  rw [add_assoc]
  exact (add_le_add he (cap_sum_le hβ.1 hx.1 hy.1)).trans
    (long_fee hβ hε hc hm ⟨hA,hm'.trans (min_le_right _ _)⟩ hd hl (le_of_lt (hub hs')))

end UniqueCFT.Rigidity.Chain.Tariff
end
