module

public import UniqueCFT.Entropy.Loop.Corner.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The graph only changes a bounded part of a long strip. A first
difference of its entropy therefore recovers the unperturbed strip rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Filter TwoSided Flux
open scoped Topology

variable {S : Finset Site → ℝ} {M Y a b C : ℝ} {f : ℝ → ℝ}

theorem chart_cost_error (hs : StripEntropy S M) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) (ha : 0 ≤ a) (b : ℝ) :
    |Flux.cost S Y a b (chart f) - stripCost S (2*Y) b| ≤ 2 * volume.real (slab Y C C) * M := by
  have he (z : ℂ) (hn : z ∉ slab Y C C) :
      z ∈ chart f ∩ slab Y a b ↔ z ∈ strip Y 0 b := by
    by_cases hy : |z.im| < Y
    · have hx := abs_lt.mp (hC _ hy)
      have hx' : z.re ≤ -C ∨ C ≤ z.re := by
        by_contra! h'
        exact hn ⟨hy,h'⟩
      simp only [slab,chart,mem_inter_iff,mem_strip,mem_ofPred_eq,hy,true_and]
      grind
    simp only [slab,mem_inter_iff,mem_strip,hy,false_and,and_false]
  have hw := clip_window (window_strip Y (-a) b) (measurable_chart hf)
  have hv := window_strip Y 0 b
  have hb : Window (slab Y C C) := window_strip _ _ _
  have hl := near_average hs.site hw hv hb he
  have hr := near_average hs.site hv hw hb (fun z hz => (he z hz).symm)
  rw [average_strip hs.translate,sub_zero] at hl hr
  change |average S (chart f ∩ strip Y (-a) b) - _| ≤ _
  exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hl]⟩

theorem chart_asymptotic (hs : StripEntropy S M) (hY : 0 < Y) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (Flux.cost S Y (a*n) (b*n) (chart f) - b*n*stripRate S (2*Y))/n)
      atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ =>
      (Flux.cost S Y (a*n) (b*n) (chart f) - stripCost S (2*Y) (b*n))/n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => ?_) ((tendsto_const_nhds
        (x := 2 * volume.real (slab Y C C) * M)).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right (chart_cost_error hs hf hC
      (mul_nonneg ha.le (Nat.cast_nonneg n)) _) (Nat.cast_nonneg n)
  have hl := (strip_limit hs.submod hs.translate hs.nonneg hs.site hY hb).sub_const
    (b * stripRate S (2*Y))
  rw [sub_self] at hl
  have hh := he.add hl
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sub_div,sub_div, mul_right_comm b _ (stripRate _ _),mul_div_cancel_right₀ _ hn'.ne']
  ring

theorem chart_integral (hs : StripEntropy S M) (hY : 0 < Y) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) (ho : Untied (active f univ Y) (clock f)) :
    (∫ y in Ioo (-Y) Y, readAt S Y f (chart f) y) = stripRate S (2*Y) := by
  let F := fun i j : ℕ => Flux.cost S Y i j (chart f) - j*stripRate S (2*Y)
  have hd := (drift_full hs.submod hs.translate hs.site hf hC ho).sub_const (stripRate S (2*Y))
  apply sub_eq_zero.mp
  apply change_zero (F := F)
  · simpa only [F,Nat.cast_add,one_mul,two_mul] using
      chart_asymptotic hs hY hf hC zero_lt_one two_pos
  · simpa only [F,Nat.cast_add,one_mul,two_mul] using
      chart_asymptotic hs hY hf hC two_pos zero_lt_one
  refine hd.congr' (Eventually.of_forall fun p => ?_)
  simp only [drift,change,F,Nat.cast_add,Nat.cast_one]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
