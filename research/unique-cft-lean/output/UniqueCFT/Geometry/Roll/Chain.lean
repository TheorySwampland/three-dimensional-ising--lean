module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite cover by equal intervals in logarithmic radius. The
overlapping windows on the right are counted at most twice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open MeasureTheory Filter Real Set
open scoped Topology

def cut (A x : ℝ) (j : ℕ) := A + j*x

theorem cut_zero (A x : ℝ) : cut A x 0 = A := by simp [cut]

theorem cut_succ (A x : ℝ) (j : ℕ) : cut A x (j+1) = cut A x j + x := by
  rw [cut, cut, Nat.cast_add, Nat.cast_one]
  ring

theorem mesh {A B : ℝ} (hab : A < B) {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] 0, p x) :
    ∃ (n : ℕ) (x : ℝ), 0 < x ∧ x ≤ 1/4 ∧ cut A x n = B ∧ p x := by
  have ht : Tendsto (fun n : ℕ => (B-A)/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hm : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 (1/4) :=
    Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨n, hn, hx, hp'⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (hm.and hp))).exists
  refine ⟨n, _, hx.1, hx.2, ?_, hp'⟩
  rw [cut, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  ring

theorem increment {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/4) : exp (2*x)-1 ≤ 4*x := by
  apply sub_le_iff_le_add.mpr
  apply (exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ 2*x) (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-2*x)]
  linarith only [mul_nonneg hx.le (show 0 ≤ 1-4*x by linarith)]

theorem chain {f g : ℝ → ℝ} {p q D A B x : ℝ} {n : ℕ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (hn : ∀ u, 0 ≤ g u)
    (hq : 0 ≤ q) (hx : 0 < x) (hu : x ≤ 1) (he : cut A x n = B)
    (hi : ∀ i < n, p * (∫ u in cut A x i..cut A x (i+1), f u) ≤
      q * (∫ u in cut A x i..cut A x (i+2), g u) + D*x) :
    p * (∫ u in A..B, f u) ≤ 2*q * (∫ u in A..(B+1), g u) + D*(B-A) := by
  have hc (i : ℕ) := intervalIntegral.integral_add_adjacent_intervals
    (hg (cut A x i) (cut A x (i+1))) (hg _ (cut A x (i+2)))
  have hs := Finset.sum_le_sum (s := Finset.range n) fun i h => hi i (Finset.mem_range.mp h)
  have hs' := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := fun j => cut A x (j+1))
    (fun _ _ => hg _ _)
  have hs₁ := intervalIntegral.sum_integral_adjacent_intervals
    (n := n) (a := cut A x) (fun _ _ => hg _ _)
  have hs₂ := intervalIntegral.sum_integral_adjacent_intervals
    (n := n) (a := cut A x) (fun _ _ => hf _ _)
  simp_rw [← hc] at hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    hs₂, hs₁, hs', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    cut_succ, cut_succ, cut_zero, he] at hs
  have hab : A ≤ B := by rw [← he, cut]; exact le_add_of_nonneg_right (by positivity)
  have hh := intervalIntegral.integral_mono_interval (a := A) (b := B) le_rfl hab
    (show B ≤ B+1 by linarith) (.of_forall hn) (hg A (B+1))
  have hh' := intervalIntegral.integral_mono_interval
    (show A ≤ A+x by linarith) (show A+x ≤ B+x by linarith) (show B+x ≤ B+1 by linarith)
    (.of_forall hn) (hg A (B+1))
  have hv : (n:ℝ) * x = B-A := by rw [← he, cut, add_sub_cancel_left]
  linarith only [hs, mul_le_mul_of_nonneg_left (add_le_add hh hh') hq,
    congrArg (fun z => D*z) hv]

end UniqueCFT.Geometry.Roll
end
