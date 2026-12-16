module

public import UniqueCFT.Lattice.Report.Window
import Mathlib.Tactic.Linarith

/-! Uniform log-distance estimates for finite positive weights.
Common nonnegative factors may vanish on parts of the alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Speed

open Real
open scoped Classical

variable {A : Type} [Fintype A] {u v w z d e : ℝ}

theorem log_sub (hu : 0 < u) (hv : 0 < v) :
    log u - log v ≤ d ↔ u ≤ exp d * v := by
  rw [← log_div hu.ne' hv.ne', log_le_iff_le_exp (div_pos hu hv), div_le_iff₀ hv]

theorem log_dist_mul (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (h : dist (log u) (log v) ≤ d) (h' : dist (log w) (log z) ≤ e) :
    dist (log (u*w)) (log (v*z)) ≤ d + e := by
  rw [log_mul hu.ne' hw.ne',log_mul hv.ne' hz.ne']
  exact (dist_add_add_le _ _ _ _).trans (add_le_add h h')

theorem log_dist_div (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (h : dist (log u) (log v) ≤ d) (h' : dist (log w) (log z) ≤ e) :
    dist (log (u/w)) (log (v/z)) ≤ d + e := by
  rw [log_div hu.ne' hw.ne',log_div hv.ne' hz.ne']
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add h h')

theorem log_dist_sum {p q : A → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∀ i, dist (log (p i)) (log (q i)) ≤ d) {f : A → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hu : 0 < ∑ i, p i * f i) (hv : 0 < ∑ i, q i * f i) :
    dist (log (∑ i, p i * f i)) (log (∑ i, q i * f i)) ≤ d := by
  rw [Real.dist_eq,abs_sub_le_iff,log_sub hu hv,log_sub hv hu]
  have he (i) := abs_sub_le_iff.mp ((Real.dist_eq _ _).symm.trans_le (h i))
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right ((log_sub (hp i) (hq i)).mp (he i).1) (hf i)).trans_eq
        (mul_assoc _ _ _)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right ((log_sub (hq i) (hp i)).mp (he i).2) (hf i)).trans_eq
        (mul_assoc _ _ _)

theorem log_dist_total {p q : A → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∀ i, dist (log (p i)) (log (q i)) ≤ d)
    (hu : 0 < ∑ i, p i) (hv : 0 < ∑ i, q i) :
    dist (log (∑ i, p i)) (log (∑ i, q i)) ≤ d := by
  simpa only [mul_one] using log_dist_sum hp hq h (f := fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one]) (by simpa only [mul_one])

theorem log_dist_mean {p q : Law A} (h : ∀ i, dist (log (p.mass i)) (log (q.mass i)) ≤ d)
    {f : A → ℝ} (hf : ∀ i, 0 ≤ f i) (hu : 0 < p.mean f) (hv : 0 < q.mean f) :
    dist (log (p.mean f)) (log (q.mean f)) ≤ d :=
  log_dist_sum p.positive q.positive h hf hu hv

theorem log_dist_mean_pair {p q : Law A} (h : ∀ i, dist (log (p.mass i)) (log (q.mass i)) ≤ d)
    {f g : A → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (h' : ∀ i, dist (log (f i)) (log (g i)) ≤ e) :
    dist (log (p.mean f)) (log (q.mean g)) ≤ d + e :=
  log_dist_total (fun i => mul_pos (p.positive i) (hf i))
    (fun i => mul_pos (q.positive i) (hg i))
    (fun i => log_dist_mul (p.positive i) (q.positive i) (hf i) (hg i) (h i) (h' i))
    (p.mean_pos hf) (q.mean_pos hg)

theorem mass_dist_log (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (h : dist (log u) (log v) ≤ d) : dist u v ≤ d := by
  have hd := dist_nonneg.trans h
  rw [Real.dist_eq,abs_sub_le_iff] at h ⊢
  have hh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (he : log a - log b ≤ d) :
      a - b ≤ d := by
    have hl := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hl
    have hh := mul_le_mul_of_nonneg_right hl ha.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne',one_mul] at hh
    exact le_trans (by linarith only [hh,mul_le_mul_of_nonneg_right he ha.le])
      (mul_le_of_le_one_right hd ha')
  exact ⟨hh hu hv hu' h.1,hh hv hu hv' h.2⟩

end UniqueCFT.Report.Speed
end
