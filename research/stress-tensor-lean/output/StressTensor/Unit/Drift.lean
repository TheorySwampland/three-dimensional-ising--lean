module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import UniqueCFT.Analysis.Quadrature.ResidueCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last step of the fixed shear calibration (unit (7)–(8)).
A bound on a whole doubling interval rules out slow or log-periodic
drift. Only the projected coefficient inherits the power rate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter
open scoped Topology

/-- `c` is the affine cell coefficient in the raw observable and `L`
the scale-dependent unit measured against a distant probe. -/
structure Fixed (c L : ℝ → ℝ) (τ ℓ : ℝ) : Prop where
  positive : 0 < ℓ
  scale : Tendsto L atTop (𝓝 ℓ)
  coefficient : Tendsto c atTop (𝓝 (-1 / ℓ))
  rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, |c R - -1 / ℓ| ≤ C * R ^ (-τ)

variable {c L : ℝ → ℝ} {τ C : ℝ}

/-- On the interval above one quarter the logarithm is four-Lipschitz. -/
private theorem log_upper {u v D : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v)
    (h : u - v ≤ D) (hd : 0 ≤ D) :
    Real.log u - Real.log v ≤ 4 * D := by
  have hp : 0 < u := by linarith
  have hq : 0 < v := by linarith
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  linarith only [h, mul_le_mul_of_nonneg_left hv hd]

private theorem weighted_log_bound {a b w D : ℝ} (hw : 0 < w)
    (ha : a * w ≤ -(1 / 2)) (hd : D ≤ 1 / 4) (h : |b - a| * w ≤ D) :
    |Real.log (-b) - Real.log (-a)| ≤ 4 * D := by
  have he : |(-b) * w - (-a) * w| ≤ D := by
    rw [← sub_mul, abs_mul, abs_of_pos hw, neg_sub_neg, abs_sub_comm]
    exact h
  have hz := (abs_nonneg _).trans he
  rw [abs_sub_le_iff] at he
  have hu : 1 / 4 ≤ -b * w := by linarith only [ha, he.2, hd]
  have hv : 1 / 4 ≤ -a * w := by linarith only [ha]
  have hb' := pos_of_mul_pos_left (show 0 < -b * w by linarith only [hu]) hw.le
  have ha' := pos_of_mul_pos_left (show 0 < -a * w by linarith only [hv]) hw.le
  have hb := abs_sub_le_iff.mpr ⟨log_upper hu hv he.1 hz, log_upper hv hu he.2 hz⟩
  rwa [Real.log_mul hb'.ne' hw.ne', Real.log_mul ha'.ne' hw.ne',
    add_sub_add_right_eq_sub] at hb

theorem log_rate (hτ : 0 < τ) (hC : 0 ≤ C)
    (hL : ∀ᶠ R in atTop, 0 < L R)
    (hprod : Tendsto (fun R => c R * L R) atTop (𝓝 (-1)))
    (hstep : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R → |c S - c R| * L R ≤ C * R ^ (-τ)) :
    ∃ b K : ℝ, 0 ≤ K ∧ ∀ᶠ R in atTop, |Real.log (-c R) - b| ≤ K * R ^ (-τ) := by
  have ht : Tendsto (fun R : ℝ => C * R ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτ).const_mul C
  have h : ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ S : ℝ, R ≤ S → S ≤ 2 * R →
      ‖Real.log (-c S) - Real.log (-c R)‖ ≤ (4 * C) * R ^ (-τ) := by
    filter_upwards [eventually_gt_atTop 0, hL, hprod.eventually_le_const
      (show (-1 : ℝ) < -(1 / 2) by norm_num), ht.eventually_le_const
        (show (0 : ℝ) < 1 / 4 by norm_num), hstep] with R hr hw hp hd hi
    refine ⟨hr, fun S hs hs' => ?_⟩
    rw [Real.norm_eq_abs, mul_assoc]
    exact weighted_log_bound hw hp hd (hi S hs hs')
  obtain ⟨s, hs⟩ := eventually_atTop.1 h
  obtain ⟨b, K, hk, hb⟩ := UniqueCFT.Rigidity.Quadrature.limit_of_double
    (F := fun R => Real.log (-c R)) (hs s le_rfl).1
      (show 0 ≤ 4 * C by positivity) hτ (fun x y hx => (hs x hx).2 y)
  exact ⟨b, K, hk, (eventually_ge_atTop s).mono fun R hr => by
    simpa only [Real.norm_eq_abs] using hb R hr⟩

/-- An eventually positive measured unit, a nonzero calibration response
and the weighted increment estimate suffice on all real radii. No a priori
bounds away from zero or infinity for the measured unit are needed. -/
theorem fixed_of_increment (hτ : 0 < τ) (hC : 0 ≤ C)
    (hL : ∀ᶠ R in atTop, 0 < L R)
    (hprod : Tendsto (fun R => c R * L R) atTop (𝓝 (-1)))
    (hstep : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R → |c S - c R| * L R ≤ C * R ^ (-τ)) :
    ∃ ℓ, Fixed c L τ ℓ := by
  obtain ⟨b, K, hk, hb⟩ := log_rate hτ hC hL hprod hstep
  have hp : ∀ᶠ R in atTop, 0 < -c R := by
    filter_upwards [hL, hprod.eventually_lt_const (by norm_num : (-1 : ℝ) < 0)] with R hw hr
    exact pos_of_mul_pos_left (by rw [neg_mul]; exact neg_pos.mpr hr) hw.le
  have ht : Tendsto (fun R : ℝ => K * R ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτ).const_mul K
  have hb' : Tendsto (fun R => Real.log (-c R)) atTop (𝓝 b) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
    simpa only [Real.dist_eq] using hb
  have hc : Tendsto c atTop (𝓝 (-Real.exp b)) := by
    refine hb'.rexp.neg.congr' ?_
    filter_upwards [hp] with R hr
    rw [Real.exp_log hr, neg_neg]
  have hn := (Real.exp_pos b).ne'
  have hl : Tendsto L atTop (𝓝 ((Real.exp b)⁻¹)) := by
    have ht' := hprod.div hc (neg_ne_zero.mpr hn)
    rw [neg_div_neg_eq, one_div] at ht'
    refine ht'.congr' ?_
    filter_upwards [hp] with R hr
    exact mul_div_cancel_left₀ _ (neg_pos.mp hr).ne
  refine ⟨(Real.exp b)⁻¹, inv_pos.mpr (Real.exp_pos b), hl, ?_, ?_⟩
  · simpa only [div_inv_eq_mul, neg_one_mul] using hc
  refine ⟨Real.exp b * (2 * K), by positivity, ?_⟩
  filter_upwards [hp, hb, ht.eventually_le_const one_pos] with R hr hr' he
  rw [div_inv_eq_mul, neg_one_mul]
  have hi := Real.abs_exp_sub_one_le (hr'.trans he)
  have heq : c R - -Real.exp b =
      -(Real.exp b * (Real.exp (Real.log (-c R) - b) - 1)) := by
    rw [Real.exp_sub, Real.exp_log hr, mul_sub, mul_div_cancel₀ _ hn, mul_one]
    ring
  rw [heq, abs_neg, abs_mul, abs_of_pos (Real.exp_pos b), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hr' (by norm_num))) (Real.exp_pos _).le

end StressTensor.Unit
end
