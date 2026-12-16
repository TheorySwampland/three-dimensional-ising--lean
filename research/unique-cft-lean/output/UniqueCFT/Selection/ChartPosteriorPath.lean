module

public import UniqueCFT.Selection.ChartPower
import Mathlib.Tactic.Linarith

/-! Path length with a contracting backward error. The terminal error
only has to be bounded. By stopping h steps short of the end, its
contribution to the distance bound is reduced by a factor θ ^ h. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.PowerControl

variable {Z : Type*} [MetricSpace Z]
variable {d : PowerControl} {θ : ℝ} {z : ℕ → Z} {E e : ℕ → ℝ} {n : ℕ}

/-- The error is measured in units of distance traveled. One inequality
pays for motion and the other propagates the terminal error to the left. -/
structure BackwardStep (d : PowerControl) (θ : ℝ) (z : ℕ → Z) (E e : ℕ → ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ e n
  estimate : ∃ v : ℝ, d.Step (E n) (E (n + 1)) v ∧
    e n ≤ d.c * v + θ * e (n + 1) ∧
    dist (z n) (z (n + 1)) + e n ≤ d.c * v + e (n + 1)

/-- A contractive posterior discrepancy and the raw observation
increments give the two inequalities after one fixed rescaling. -/
theorem BackwardStep.of_reading {v C D F a : ℝ}
    (hstep : d.Step (E n) (E (n + 1)) v) (he : 0 ≤ e n) (he' : 0 ≤ e (n + 1))
    (ha : 0 ≤ a) (hF : 0 ≤ F) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hθ : (a + F) * θ ≤ a) (hc : D + (a + F) * C ≤ d.c)
    (hback : e n ≤ θ * e (n + 1) + C * v)
    (hread : dist (z n) (z (n + 1)) ≤ D * v + F * e n) :
    d.BackwardStep θ z E (fun j => a * e j) n := by
  have hv := mul_le_mul_of_nonneg_right hc hstep.1
  refine ⟨mul_nonneg ha he, v, hstep, ?_, ?_⟩
  · linarith only [hv, mul_le_mul_of_nonneg_left hback ha, mul_nonneg hD hstep.1,
      mul_nonneg (mul_nonneg hF hC) hstep.1]
  · linarith only [hv, hread, mul_le_mul_of_nonneg_left hback (add_nonneg ha hF),
      mul_le_mul_of_nonneg_right hθ he']

variable {l r k : ℕ}

/-- Telescoping the motion inequality gives an endpoint correction. -/
theorem backward_distance (hlr : l ≤ r) (he : 0 ≤ e r)
    (h : ∀ n, l ≤ n → n < r → d.BackwardStep θ z E e n) :
    dist (z l) (z r) ≤ d.primitive (E r) - d.primitive (E l) + e r := by
  have hsum : ∑ n ∈ Finset.Ico l r, dist (z n) (z (n + 1)) ≤
      ∑ n ∈ Finset.Ico l r, ((d.primitive (E (n + 1)) + e (n + 1)) -
        (d.primitive (E n) + e n)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨v, hs, _, hz⟩ := (h n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2).estimate
    linarith only [hz, d.step_le hs]
  have hel : 0 ≤ e l := hlr.eq_or_lt.elim (fun h' => h'.symm ▸ he)
    (fun h' => (h l le_rfl h').nonneg)
  rw [Finset.sum_Ico_sub (fun n => d.primitive (E n) + e n) hlr] at hsum
  exact (dist_le_Ico_sum_dist z hlr).trans (by linarith only [hsum, hel])

/-- No separate bound on a convolution of residuals is needed.
The power primitive pays directly for all the intervening forcing. -/
theorem backward_cost (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hrk : r ≤ k)
    (h : ∀ n, r ≤ n → n < k → d.BackwardStep θ z E e n) :
    e r ≤ d.primitive (E k) - d.primitive (E r) + θ ^ (k - r) * e k := by
  refine Nat.decreasingInduction' (motive := fun j =>
    e j ≤ d.primitive (E k) - d.primitive (E j) + θ ^ (k - j) * e k) ?_ hrk (by simp)
  intro n hnk hrn ih
  obtain ⟨v, hs, hb, _⟩ := (h n hrn hnk).estimate
  have hcost : 0 ≤ d.primitive (E k) - d.primitive (E (n + 1)) := by
    rw [← Finset.sum_Ico_sub (fun j => d.primitive (E j)) hnk]
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    obtain ⟨w, hw, _⟩ := (h j (by omega) hu).estimate
    exact (mul_nonneg d.speed hw.1).trans (d.step_le hw)
  rw [show k - n = k - (n + 1) + 1 by omega, pow_succ']
  linarith only [hb, d.step_le hs, mul_le_mul_of_nonneg_left ih hθ,
    mul_le_of_le_one_left hcost hθ']

/-- The two inequalities combine without a loss depending on the segment length. -/
theorem trimmed_distance (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hlr : l ≤ r) (hrk : r ≤ k)
    (he : 0 ≤ e k) (h : ∀ n, l ≤ n → n < k → d.BackwardStep θ z E e n) :
    dist (z l) (z r) ≤ d.primitive (E k) - d.primitive (E l) + θ ^ (k - r) * e k := by
  have her : 0 ≤ e r := hrk.eq_or_lt.elim (fun h' => h'.symm ▸ he)
    (fun h' => (h r hlr h').nonneg)
  have hdist := backward_distance hlr her (fun n hn hn' => h n hn (hn'.trans_le hrk))
  have hcost := backward_cost hθ hθ' hrk (fun n hn hn' => h n (hlr.trans hn) hn')
  linarith only [hdist, hcost]

end UniqueCFT.Selection.PowerControl
end
