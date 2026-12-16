module

public import UniqueCFT.Entropy.Loop.TorqueBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sublinear boundary cost forces a vanishing bulk difference. Both
window endpoints tend to infinity independently, so the one-step
limit is uniform over every diagonal used in the sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M Y a b C : ℝ} {A : Set ℂ}

theorem strip_limit (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (hY : 0 < Y) (ha : 0 < a) :
    Tendsto (fun n : ℕ => stripCost S (2*Y) (a*n) / n)
      atTop (𝓝 (a * stripRate S (2*Y))) := by
  have hu := ((tendsto_stripRate hs ht hp hm (mul_pos two_pos hY).le).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).const_mul a
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  change a * (stripCost S (2*Y) (a*n) / (a*n)) = _
  rw [mul_div_assoc', mul_div_mul_left _ _ ha.ne']

theorem gap_limit (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (h₀ : S ∅ = 0)
    (hY : 0 < Y) (hA : MeasurableSet A) {f : ℝ → ℝ} (hf : Measurable f)
    (hC : ∀ y : ℝ, |y| < Y → |f y| < C) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => gap S Y (a*n) (b*n) A (chart f) / n) atTop (𝓝 0) := by
  have ht' := (((strip_limit hs ht hp hm hY ha).add (strip_limit hs ht hp hm hY hb)).sub
    (strip_limit hs ht hp hm hY (add_pos ha hb))).add
      ((tendsto_const_nhds (x := 4 * volume.real (slab Y C C) * M)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_mul a b, sub_self, zero_add] at ht'
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (gap_lower hs hA (measurable_chart hf) _ _ _) (Nat.cast_nonneg _)) ?_ ht'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := gap_upper hs ht hm h₀ hA hf hC (mul_pos ha hn') (mul_pos hb hn')
  rw [← add_mul] at hl
  simpa only [add_div,sub_div] using div_le_div_of_nonneg_right hl hn'.le

def change (F : ℕ → ℕ → ℝ) (p : ℕ × ℕ) := F p.1 (p.2+1) - F (p.1+1) p.2

theorem change_bound {F : ℕ → ℕ → ℝ} {k : ℝ} {N : ℕ}
    (h : ∀ x y, N ≤ x → N ≤ y → k ≤ change F (x,y)) (n : ℕ) (hn : N ≤ n) :
    (n : ℝ) * k ≤ F n (n+n) - F (n+n) n := by
  have he (j m : ℕ) : (j : ℝ) * k ≤ F (n+m) (n+j) - F (n+m+j) n := by
    induction j generalizing m with
    | zero => simp
    | succ j ih =>
      have h₁ := h (n+m) (n+j) (by omega) (by omega)
      have h₂ := ih (m+1)
      simp only [change] at h₁
      rw [← Nat.add_assoc n m, show n+m+1+j = n+m+j.succ by omega] at h₂
      rw [Nat.cast_succ, add_mul, one_mul,← Nat.add_assoc n j 1]
      linarith only [h₁,h₂]
  simpa using he n 0

theorem change_zero {F : ℕ → ℕ → ℝ} {q : ℝ}
    (hl : Tendsto (fun n : ℕ => F n (n+n) / n) atTop (𝓝 0))
    (hr : Tendsto (fun n : ℕ => F (n+n) n / n) atTop (𝓝 0))
    (h : Tendsto (change F) atTop (𝓝 q)) : q = 0 := by
  have nonpos {G : ℕ → ℕ → ℝ} {r : ℝ}
      (ha : Tendsto (fun n : ℕ => G n (n+n) / n) atTop (𝓝 0))
      (hb : Tendsto (fun n : ℕ => G (n+n) n / n) atTop (𝓝 0))
      (ht : Tendsto (change G) atTop (𝓝 r)) : r ≤ 0 := by
    by_contra! hr
    obtain ⟨p,hp⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_nhds
      (half_lt_self hr)))
    let N := max p.1 p.2
    have hn (x y : ℕ) (hx : N ≤ x) (hy : N ≤ y) : r/2 ≤ change G (x,y) :=
      (hp _ ⟨(le_max_left _ _).trans hx,(le_max_right _ _).trans hy⟩).le
    have hc : r/2 ≤ 0 - 0 := by
      apply ge_of_tendsto (ha.sub hb)
      filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn' hp'
      rw [← sub_div, le_div_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
      exact change_bound hn n hn'
    linarith only [hr,hc]
  refine le_antisymm (nonpos hl hr h) (neg_nonpos.mp ?_)
  have h' : Tendsto (change (fun i j => -F i j)) atTop (𝓝 (-q)) := by
    exact h.neg.congr' (Eventually.of_forall fun p => by simp only [change,neg_sub_neg,neg_sub])
  exact nonpos (by simpa only [neg_div,neg_zero] using! hl.neg)
    (by simpa only [neg_div,neg_zero] using! hr.neg) h'

theorem gap_change_zero (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (h₀ : S ∅ = 0)
    (hY : 0 < Y) (hA : MeasurableSet A) {f : ℝ → ℝ} (hf : Measurable f)
    (hC : ∀ y : ℝ, |y| < Y → |f y| < C) {q : ℝ}
    (h : Tendsto (change fun a b => gap S Y a b A (chart f)) atTop (𝓝 q)) : q = 0 := by
  apply change_zero _ _ h
  · simpa only [Nat.cast_add,one_mul,two_mul] using
      gap_limit hs ht hp hm h₀ hY hA hf hC zero_lt_one two_pos
  simpa only [Nat.cast_add,one_mul,two_mul] using
    gap_limit hs ht hp hm h₀ hY hA hf hC two_pos zero_lt_one

end UniqueCFT.Entropy.Sweep.Flux
end
