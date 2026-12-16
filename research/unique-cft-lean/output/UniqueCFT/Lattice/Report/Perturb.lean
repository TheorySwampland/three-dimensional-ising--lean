module

public import UniqueCFT.Lattice.Report.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stability of the microscopic row error. Relative domination of
posterior probabilities gives an additive error independent of how
unlikely the output was. For perturbations of an unnormalized rule,
only a bound on the original label probability is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]

namespace Law

/-- The sum of absolute differences of probabilities, without a half. -/
def distance (p q : Law X) : ℝ := ∑ x, |p.mass x - q.mass x|

theorem distance_of_domination (p q : Law X) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x, (1 - τ) * p.mass x ≤ q.mass x) : p.distance q ≤ 2 * τ := by
  have he (x : X) :
      |p.mass x - q.mass x| ≤ τ * p.mass x + (q.mass x - (1 - τ) * p.mass x) := by
    have hn := mul_nonneg hτ (p.positive x).le
    exact abs_le.mpr ⟨by linarith only [hn], by linarith only [h x]⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => he x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    p.total, q.total]
  linarith

theorem mean_difference (p q : Law X) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |q.mean f - p.mean f| ≤ p.distance q := by
  rw [abs_sub_comm, mean, mean, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

theorem mean_difference_centered (p q : Law X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2) : q.mean f ≤ p.mean f + p.distance q := by
  have hh := p.mean_difference q (f := fun x => f x - 1) (fun x =>
    abs_le.mpr ⟨by linarith only [(hf x).1], by linarith only [(hf x).2]⟩)
  rw [mean_sub, mean_sub, mean_const, mean_const] at hh
  linarith only [(abs_le.mp hh).2]

theorem posterior_distance (p : Law X) (T S : X → Law A) (a : A) :
    (p.bind T).mass a * (p.posterior T a).distance (p.posterior S a) ≤
      2 * p.mean (fun x => |(T x).mass a - (S x).mass a|) := by
  let u := (p.bind T).mass a
  let v := (p.bind S).mass a
  let r := p.posterior T a
  let s := p.posterior S a
  have hu : 0 < u := Law.positive _ _
  have hv : 0 < v := Law.positive _ _
  have h (x : X) : u * |r.mass x - s.mass x| ≤
      p.mass x * |(T x).mass a - (S x).mass a| + |v - u| * s.mass x := by
    have he : u * (r.mass x - s.mass x) =
        p.mass x * ((T x).mass a - (S x).mass a) + (v - u) * s.mass x := by
      have h₁ : u * r.mass x = p.mass x * (T x).mass a := mul_div_cancel₀ _ hu.ne'
      have h₂ : v * s.mass x = p.mass x * (S x).mass a := mul_div_cancel₀ _ hv.ne'
      linarith only [h₁, h₂]
    rw [← abs_of_pos hu, ← abs_mul, he]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (p.positive x), abs_of_pos (s.positive x), abs_of_pos hu]
  have hmean : |v - u| ≤ p.mean (fun x => |(T x).mass a - (S x).mass a|) := by
    rw [abs_sub_comm]
    simpa only [mean_sub, u, v, bind_mass] using
      p.abs_mean_le (fun x => (T x).mass a - (S x).mass a)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s.total, mul_one] at hsum
  exact hsum.trans (by rw [two_mul]; exact add_le_add_right hmean _)

end Law

/-- Density of a genuine joint law relative to its independent marginals.
Only the right normalization is used by the stability estimates. -/
structure StochasticRows (q : Law Y) (W : X × Y → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ W z
  normalized : ∀ x, q.mean (fun y => W (x, y)) = 1

namespace StochasticRows

variable {q : Law Y} {W : X × Y → ℝ} (h : StochasticRows q W)

include h

theorem center_change (p r : Law X) :
    q.mean (fun y => |p.mean (fun x => W (x, y)) - r.mean (fun x => W (x, y))|) ≤
      p.distance r := by
  have he (y) : |p.mean (fun x => W (x, y)) - r.mean (fun x => W (x, y))| ≤
      ∑ x, |p.mass x - r.mass x| * W (x, y) := by
    rw [Law.mean, Law.mean, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (h.nonneg _)]
  apply (q.mean_mono he).trans
  rw [q.mean_sum Finset.univ (fun x y => |p.mass x - r.mass x| * W (x, y))]
  simp only [Law.mean_const_mul, h.normalized, mul_one, Law.distance, le_refl]

theorem deviation (p : Law X) (x : X) :
    q.mean (fun y => |W (x, y) - p.mean (fun z => W (z, y))|) ≤ 2 := by
  have he (y) : |W (x, y) - p.mean (fun z => W (z, y))| ≤
      W (x, y) + p.mean (fun z => W (z, y)) := by
    simpa only [abs_of_nonneg (h.nonneg _),
      abs_of_nonneg (p.mean_nonneg (fun z => h.nonneg (z, y)))] using
      abs_sub (W (x, y)) (p.mean (fun z => W (z, y)))
  apply (q.mean_mono he).trans
  rw [Law.mean_add, h.normalized, q.mean_comm p]
  norm_num [h.normalized, Law.mean_const]

theorem loss_change {B : Type*} [Fintype B] (p : Law X) (T : X → Law A)
    (S : X → Law B) (a : A) (b : B) :
    loss p q S W b ≤ loss p q T W a + 2 * (p.posterior T a).distance (p.posterior S b) := by
  let u := p.posterior T a
  let v := p.posterior S b
  let g := fun x y => |W (x, y) - u.mean (fun z => W (z, y))|
  have h₁ := u.mean_difference_centered v (f := fun x => q.mean (g x))
    (fun x => ⟨q.mean_nonneg (fun _ => abs_nonneg _), h.deviation u x⟩)
  have h₂ := h.center_change u v
  have he (y) : v.mean (fun x => |W (x, y) - v.mean (fun z => W (z, y))|) ≤
      v.mean (fun x => g x y) + |u.mean (fun z => W (z, y)) - v.mean (fun z => W (z, y))| := by
    have hh := v.mean_mono (fun x => abs_sub_le (W (x, y)) (u.mean (fun z => W (z, y)))
      (v.mean (fun z => W (z, y))))
    rwa [Law.mean_add, Law.mean_const] at hh
  have hle := q.mean_mono he
  rw [Law.mean_add] at hle
  rw [v.mean_comm q g, u.mean_comm q g] at h₁
  refine hle.trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [two_mul, ← add_assoc]
  rfl

end StochasticRows
end UniqueCFT.Report
end
