module

public import UniqueCFT.Analysis.Rigidity.Ward.FlowPower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial growth under a nilpotent flow consumes only a
fraction of the exponential error in the cutoff calibration.
The comparison allows both radii to run along shifted sequences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Real
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ → ℝ} {n : ℕ → ℕ} {α c M N : ℝ}

private theorem compare_exp {s α c d : ℝ} {n : ℕ} (ha : 0 ≤ α) (hc : 0 ≤ c)
    (hs : n*α ≤ s) (hd : d ≤ c) :
    exp (s * (-c)) ≤ (exp (-(α*d)))^n := by
  rw [←exp_natCast_mul,exp_le_exp]
  have ht := mul_le_mul_of_nonneg_right hs hc
  have hu := mul_le_mul_of_nonneg_left hd (mul_nonneg (Nat.cast_nonneg n) ha)
  linarith only [ht,hu]

theorem calibration_decay (ha : 0 < α) (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hs : ∀ᶠ k in atTop, n k * α ≤ s k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ k in atTop,
      M/(exp (s k))^c + N*(exp (s k))^(-1/2:ℝ) ≤ (M+N)*r^(n k) := by
  let d := min c (1/2)
  have hd : 0 < d := lt_min hc (by norm_num)
  refine ⟨exp (-(α*d)),exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hd)),?_⟩
  filter_upwards [hs] with k hk
  rw [div_eq_mul_inv,←rpow_neg (exp_pos _).le,←exp_mul,←exp_mul,
    show (-1/2:ℝ) = -(1/2) by ring,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (compare_exp ha.le hc.le hk (min_le_left _ _)) hM)
    (mul_le_mul_of_nonneg_left (compare_exp ha.le (by norm_num) hk (min_le_right _ _)) hN)

private theorem lose_degree (τ : ℝ) (m : ℕ) {r q : ℝ} (hr : 0 < r) (hq : r < q) :
    ∀ᶠ k : ℕ in atTop,
      (1+|k*τ|)^m*r^k ≤ (1+|τ|)^m*q^k := by
  have hq' := hr.trans hq
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one m
    (div_nonneg hr.le hq'.le) ((div_lt_one hq').mpr hq)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds zero_lt_one)] with k hk he
  have hu : (k:ℝ)^m*r^k ≤ q^k := by
    rw [div_pow,←mul_div_assoc] at he
    exact (div_lt_one (pow_pos hq' k)).mp he |>.le
  have hh : 1 + |k*τ| ≤ k*(1+|τ|) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k),mul_add,mul_one]
    exact add_le_add_left (show 1 ≤ (k:ℝ) by exact_mod_cast hk) _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh m)
    (pow_nonneg hr.le k)).trans
  rw [mul_pow,mul_comm ((k:ℝ)^m),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem conjugate_decay {D : F →L[ℝ] F} (hD : IsNilpotent D) (τ : ℝ)
    {R : ℕ → F →L[ℝ] F} (hn : Tendsto n atTop atTop)
    {r q L : ℝ} (hr : 0 < r) (hq : r < q) (hL : 0 ≤ L)
    (hR : ∀ᶠ k in atTop, ‖R k‖ ≤ L*r^(n k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x : F,
      ‖flow D (n k*τ) (R k (flow D (-(n k*τ)) x))‖ ≤ C*q^(n k)*‖x‖ := by
  obtain ⟨m,hm⟩ := hD
  obtain ⟨C,hC,hc⟩ := flow_growth hm
  refine ⟨C*C*L*(1+|τ|)^(m+m),by positivity,?_⟩
  filter_upwards [hR,hn.eventually (lose_degree τ (m+m) hr hq)] with k hk he x
  let t := (n k:ℝ)*τ
  let G := C*(1+|t|)^m
  have hg : 0 ≤ G := by unfold G; positivity
  have hf : ‖flow D (-t)‖ ≤ G := by simpa only [abs_neg] using hc (-t)
  have hi : ‖R k (flow D (-t) x)‖ ≤ L*r^(n k)*(G*‖x‖) :=
    ((R k).le_opNorm _).trans (mul_le_mul hk
      (((flow D (-t)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg x)))
        (norm_nonneg _) (by positivity))
  apply ((flow D t).le_opNorm _).trans
  apply (mul_le_mul (hc t) hi (norm_nonneg _) hg).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C*C*L*((1+|t|)^(m+m)*r^(n k)) ≤
    C*C*L*(1+|τ|)^(m+m)*q^(n k) from ?_) (norm_nonneg x))
  · unfold G
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [mul_assoc (C*C*L)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end UniqueCFT.Rigidity.Ward
end
