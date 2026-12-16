module

public import UniqueCFT.Entropy.SweepLoop
public import UniqueCFT.Entropy.Strip.Ceiling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The circular-sweep differential inequality and perimeter upper bound
from the single separated-disk exterior estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Filter
variable {S : Finset Site → ℝ} {C d r b w : ℝ}

/-- The input on two concentric disks with gap w is an estimate on three
bounded-region entropies of the same lattice state. -/
def DiskExterior (S : Finset Site → ℝ) (C d : ℝ) : Prop :=
  ∀ r w : ℝ, 0 < r → 0 < w → d ≤ w →
    exteriorCost S (ball 0 r) (ball 0 (r+w)) ≤ C * (1 + r/w)

theorem average_ball_translate (hs : TranslationInvariant S) (x : ℂ) (r : ℝ) :
    average S (ball x r) = diskCost S r := by
  apply average_translate hs (window_ball 0 r) (window_ball x r) (-x)
  intro z
  rw [mem_ball, mem_ball, dist_zero_right, dist_eq_norm, sub_eq_neg_add]

theorem exteriorCost_ball_translate (hs : TranslationInvariant S) (x : ℂ) (u v : ℝ) :
    exteriorCost S (ball x u) (ball x v) = exteriorCost S (ball 0 u) (ball 0 v) := by
  have he := average_translate hs ((window_ball 0 v).sdiff (window_ball 0 u))
    ((window_ball x v).sdiff (window_ball x u)) (-x) (by
      intro z
      simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, sub_eq_neg_add,neg_zero,zero_add])
  rw [exteriorCost, exteriorCost, he, average_ball_translate hs x, average_ball_translate hs x]
  rfl

theorem DiskExterior.shortTube_bound (hd : DiskExterior S C d) (hs : TranslationInvariant S)
    (he : ExteriorMonotone S) (hr : 0 < r) (hw : d ≤ r/4) :
    mutualCost S (shortTube r 1) (shortTube r (-1)) ≤ 69 * C := by
  apply (shortTube_mutual_le he hr).trans
  rw [exteriorCost_ball_translate hs, show 69*r/4 = 17*r + r/4 by ring]
  apply (hd _ _ (by linarith) (by linarith) hw).trans
  exact le_of_eq (by field_simp; ring)

theorem DiskExterior.differential (hd : DiskExterior S C d) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (he : ExteriorMonotone S)
    (hr : 0 < r) (hw : d ≤ r/4) (hg : ContinuousAt (rootMean S) r) :
    diskCost S (3*r) + diskCost S r ≤ 4*r * deriv (diskCost S) r + 141*C/2 := by
  have hi := hd.shortTube_bound hs he hr hw
  have hj := hd r (2*r) hr (by linarith) (by linarith)
  rw [show r + 2*r = 3*r by ring, show r/(2*r) = 1/2 by field_simp] at hj
  linarith only [disk_loop_le h hs hb hr hg, hi, hj]

theorem DiskExterior.ae_differential (hd : DiskExterior S C d) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (he : ExteriorMonotone S) :
    ∀ᵐ r ∂volume, 0 < r → 4*d ≤ r →
      diskCost S (3*r) + diskCost S r ≤ 4*r * deriv (diskCost S) r + 141*C/2 := by
  filter_upwards [ae_continuousAt_rootMean h hb] with r hg hr hw
  exact hd.differential h hs hb he hr (by linarith) hg

theorem DiskExterior.perimeter (hd : DiskExterior S C d) (hb : SiteBound S b) (h₀ : S ∅ = 0)
    (hr : 0 < r) (hw : 0 < w) (hw' : d ≤ w) :
    2 * diskCost S r ≤ C * (1 + r/w) + 2 * Real.pi * w * (2*r + w) * b := by
  have ha := twice_average_le_exterior hb h₀ (window_ball 0 r) (window_ball 0 (r+w))
    (ball_subset_ball (le_add_of_nonneg_right hw.le))
  rw [area_ball _ (add_pos hr hw).le, area_ball _ hr.le] at ha
  unfold diskCost
  linarith only [ha,hd _ _ hr hw hw']

theorem DiskExterior.linear_bound (hd : DiskExterior S C d) (hb : SiteBound S b)
    (h₀ : S ∅ = 0) : ∃ M : ℝ, ∀ r : ℝ, 1 ≤ r → diskCost S r ≤ M * r := by
  obtain ⟨w,hw⟩ := exists_gt (max 0 d)
  obtain ⟨hw,hw'⟩ := max_lt_iff.mp hw
  refine ⟨(C / w + 4 * Real.pi * w * b + |C + 2 * Real.pi * w^2 * b|) / 2, ?_⟩
  intro r hr
  have hc := hd.perimeter hb h₀ (zero_lt_one.trans_le hr) hw hw'.le
  have ha := le_mul_of_one_le_right (abs_nonneg (C + 2 * Real.pi * w^2 * b)) hr
  rw [mul_add C, mul_one, show C * (r/w) = C/w*r by ring] at hc
  linarith only [hc,ha,le_abs_self (C + 2 * Real.pi * w^2 * b)]

end UniqueCFT.Entropy.Sweep
end
