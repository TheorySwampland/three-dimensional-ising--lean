module

public import UniqueCFT.Entropy.Inner.Polygon.Slope
public import UniqueCFT.Geometry.Polygon.Cycle
public import UniqueCFT.Geometry.Polygon.Dilation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split an increase of all n side lengths into n horizontal extensions,
each followed by a rigid motion. For every fixed extension length, all
intermediate readings converge to the original reading as h decreases
to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon
open scoped Pointwise
variable {S : Finset Site → ℝ} {M l r h : ℝ} {n k : ℕ}

theorem window_partial (n k : ℕ) (l h r : ℝ) :
    Window (partialBody n k l h r) :=
  window_swept _ (compact_frame (sideTable n k l h)).isBounded

theorem partial_step (hs : TranslationInvariant S) (hk : k < n)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (r : ℝ) :
    average S (partialBody n (k+1) l h r) =
      elongated S (partialBody n k l h r) h := by
  cases n with
  | zero => omega
  | succ m =>
    have hw := window_partial (m+1) k l h r
    have ho := open_body (sideTable (m+1) k l h) r
    have hm := average_rigid hs (window_partial (m+1) (k+1) l h r)
      (window_extend hw ho (-h) 0) (offset m (l+h)) (cycle (m+1)) (by
        intro z
        rw [rotation_apply]
        exact partial_cycle m k hk hl hh r z)
    rw [average_extend hs hw ho, zero_sub, neg_neg] at hm
    exact hm.symm

theorem average_side_sum (ht : TranslationInvariant S) (n : ℕ)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (r : ℝ) :
    average S (rounded n (l+h) r) - average S (rounded n l r) =
      ∑ k ∈ Finset.range n, (elongated S (partialBody n k l h r) h -
        elongated S (partialBody n k l h r) 0) := by
  let F := fun k => average S (partialBody n k l h r)
  have he : average S (rounded n (l+h) r) - average S (rounded n l r) =
      ∑ k ∈ Finset.range n, (F (k+1) - F k) := by
    rw [Finset.sum_range_sub, show F n = _ from congrArg (average S) (partial_last n l h r),
      show F 0 = _ from congrArg (average S) (partial_zero n l h r)]
  rw [he]
  exact Finset.sum_congr rfl fun k hk => by
    rw [elongated_zero]
    exact congrArg (· - F k) (partial_step ht (Finset.mem_range.mp hk) hl hh r)

theorem average_dilate_bound (hb : SiteBound S M) {A B : Set ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hw : Window A) (hv : Window B) (hle : A ⊆ B) (hge : B ⊆ a • A) :
    |average S B - average S A| ≤ (a^2 * volume.real A - volume.real A) * M := by
  have hv' : volume (a • A) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.bounded.measure_lt_top.ne
  have he := measureReal_mono (μ := volume) hge hv'
  rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume ha,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at he
  have hh := average_abs_sub_le hb hv hw
  rw [sdiff_eq_empty.mpr hle, measureReal_empty, add_zero,
    measureReal_sdiff hle hw.measurable hv.bounded.measure_lt_top.ne] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right he _)
    ((abs_nonneg _).trans (hb 0 ∅)))

theorem tendsto_partial (hb : SiteBound S M) (hl : 0 < l) (n k : ℕ) (r t : ℝ) :
    Tendsto (fun h => elongated S (partialBody n k l h r) t) (𝓝[>] 0)
      (𝓝 (elongated S (rounded n l r) t)) := by
  let A := extend (rounded n l r) 0 t
  have h₁ : Tendsto (fun h => (l+h)/l) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [add_zero,div_self hl.ne'] using
      ((tendsto_const_nhds (x := l)).add
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).div_const l
  have h₂ := (((h₁.pow 2).mul_const (volume.real A)).sub_const (volume.real A)).mul_const M
  rw [one_pow, one_mul, sub_self, zero_mul] at h₂
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₂
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Real.norm_eq_abs]
  exact average_dilate_bound hb (div_pos (add_pos hl hh) hl).le
    (window_extend (window_rounded _ _ _) (open_rounded _ _ _) _ _)
    (window_extend (window_partial _ _ _ _ _) (open_body _ _) _ _)
    (extend_subset (partial_bounds n k l r hh.le).1 _ _)
    (partial_extend_dilate hl hh.le n k r t)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
