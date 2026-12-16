module

public import UniqueCFT.Selection.PotentialAdvance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reversing the middle unequal-angle reading cancels it exactly.
In logarithmic coordinates a single bounded multiplier suffices
for both physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real

variable {S : Finset Site → ℝ} {M s u β η a b x y : ℝ}

def cost (S : Finset Site → ℝ) (s u β : ℝ) :=
  8 * payment S s u β + discrepancy S s β

theorem payment_nonneg (h : StripEntropy S M) (hs : 0 < s) (u : ℝ) (hb : 0 < β)
    (hp : β < π) : 0 ≤ payment S s u β := by
  have hw := tail_payment h zero_lt_one hs u hb hp
  rw [one_mul, one_mul] at hw
  rw [← hw]
  exact div_nonneg (wedge h zero_lt_one hs u hb hp).work_nonneg hb.le

theorem cost_nonneg (h : StripEntropy S M) (hs : 0 < s) (u : ℝ) (hb : 0 < β)
    (hp : β < π) : 0 ≤ cost S s u β :=
  add_nonneg (mul_nonneg (by norm_num) (payment_nonneg h hs u hb hp))
    (discrepancy_nonneg h hs hb hp)

theorem paired_step (h : StripEntropy S M) (g : Balance S η)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) :
    force S s u β - force S s u (β/2) ≤ cost S s u β / s + cost S u s β / u := by
  have hh := half_mem hb
  have hp := hb.2.trans_lt g.angle
  have hmid : mixed S s β u (β/2) = mixed S u (β/2) s β := by
    rw [g.same u s hu hs _ hh β ⟨(half_lt_self hb.1).le,hb.2⟩]
    exact reverse_integral S hs hu ⟨hb.1,hp⟩ ⟨hh.1,hh.2.trans_lt g.angle⟩
  have h₁ := force_step h g hs hu hb hh (half_lt_self hb.1).le
  have h₂ := force_step h g hu hs hb hb le_rfl
  rw [hmid] at h₁
  rw [g.symmetric hs hu hb]
  unfold cost force
  linarith only [h₁,h₂]

def multiplier (a b : ℝ) := π * (1 + exp (b-a))

theorem multiplier_pos (a b : ℝ) : 0 < multiplier a b := by
  unfold multiplier
  positivity

theorem multiplier_bound (hx : a ≤ x) (hy : y ≤ b) (t : ℝ) :
    π * (exp (t+x) + exp (t+y)) / exp (t+x) ≤ multiplier a b := by
  rw [mul_div_assoc, add_div, div_self (exp_pos _).ne', ← exp_sub]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (exp_le_exp.mpr (by linarith)) _) pi_pos.le

theorem profile_bound (h : StripEntropy S M) (g : Balance S η)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (t : ℝ) (hb : β ∈ Ioc 0 η) :
    let R := exp t * exp x
    let r := exp t * exp y
    angleJump (loopProfile S (force S) (t+x,t+y)) β ≤
      8 * (multiplier a b * (payment S r R β + payment S R r β)) +
      multiplier a b * (discrepancy S R β + discrepancy S r β) := by
  have hR := exp_pos (t+x)
  have hr := exp_pos (t+y)
  have hp := hb.2.trans_lt g.angle
  have ht := mul_le_mul_of_nonneg_left (paired_step h g hR hr hb)
    (mul_pos pi_pos (add_pos hR hr)).le
  have h₁ := mul_le_mul_of_nonneg_right (multiplier_bound hx.1.le hy.2.le t)
    (cost_nonneg h hR (exp (t+y)) hb.1 hp)
  have h₂ := mul_le_mul_of_nonneg_right (multiplier_bound hy.1.le hx.2.le t)
    (cost_nonneg h hr (exp (t+x)) hb.1 hp)
  simp only [angleJump, loopProfile, add_sub_add_left_eq_sub]
  simp only [cost,div_eq_mul_inv,exp_add] at ht h₁ h₂ ⊢
  linarith only [ht,h₁,h₂]

end UniqueCFT.Selection.WingMotion
end
