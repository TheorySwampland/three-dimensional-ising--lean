module

public import UniqueCFT.Entropy.Inner.Polygon.Elongation
public import UniqueCFT.Geometry.Polygon.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A long horizontal extension agrees with the full-width strip away
from the two ends. Its discrepancy has an absolute area bound uniform
in the extension length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M q r c D t : ℝ} {A : Set ℂ} {z : ℂ}

/-- Vertical centering before comparing with the reference strip. -/
def aligned (c : ℝ) (A : Set ℂ) := {z | (c:ℂ)*Complex.I + z ∈ A}

theorem aligned_open (ha : IsOpen A) (c : ℝ) : IsOpen (aligned c A) :=
  ha.preimage (continuous_const.add continuous_id)

theorem aligned_window (ha : Window A) (c : ℝ) : Window (aligned c A) := by
  refine ⟨ha.measurable.preimage (measurable_const.add measurable_id), ?_⟩
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp ha.bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖(c:ℂ)*Complex.I‖, ?_⟩
  intro z hz
  have he := norm_sub_le ((c:ℂ)*Complex.I + z) ((c:ℂ)*Complex.I)
  rw [add_sub_cancel_left] at he
  exact he.trans (add_le_add_left (hR _ hz) _)

theorem aligned_height (ha : Complex.im '' A = Ioo (c-q) (c+q)) :
    Complex.im '' aligned c A = Ioo (-q) q := by
  have he (x : ℂ) : ((c:ℂ)*Complex.I + x).im = c + x.im := by simp
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hu : ((c:ℂ)*Complex.I+x).im ∈ Ioo (c-q) (c+q) := ha ▸ mem_image_of_mem _ hx
    rw [he] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  · intro hy
    have hu : c+y ∈ Complex.im '' A := by
      rw [ha]; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    obtain ⟨x,hx,hxy⟩ := hu
    refine ⟨x - (c:ℂ)*Complex.I, by change (c:ℂ)*Complex.I + _ ∈ A; simpa using hx, ?_⟩
    simp [hxy]

theorem elongated_aligned (ht : TranslationInvariant S) (hw : Window A)
    (ho : IsOpen A) (c t : ℝ) : elongated S (aligned c A) t = elongated S A t := by
  apply average_translate ht (window_extend hw ho 0 t)
    (window_extend (aligned_window hw c) (aligned_open ho c) 0 t) ((c:ℂ)*Complex.I)
  intro x
  simp only [Geometry.Polygon.extend, aligned, mem_ofPred_eq, add_sub_assoc]

private theorem corridor (ha : Complex.im '' A = Ioo (-q) q)
    (hb : ∀ x ∈ A, |x.re| ≤ D) (hD : 0 < D)
    (hz : z ∈ extend A 0 t \ strip q 0 t ∨ z ∈ strip q 0 t \ extend A 0 t) :
    z ∈ ball 0 (D+q) ∪ ball (t:ℂ) (D+q) := by
  have he : |z.im| < q ∧ -D ≤ z.re ∧ z.re ≤ t+D := by
    rcases hz with ⟨⟨u,hu,hz⟩,_⟩ | ⟨⟨hy,hx,hx'⟩,_⟩
    · have hy : (z - (u:ℂ)).im ∈ Ioo (-q) q := ha ▸ mem_image_of_mem _ hz
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hy
      have hx := abs_le.mp (hb _ hz)
      simp only [Complex.sub_re,Complex.ofReal_re] at hx
      exact ⟨abs_lt.mpr hy, by linarith [hx.1,hu.1], by linarith [hx.2,hu.2]⟩
    · exact ⟨hy, by linarith, by linarith⟩
  have he' : z.re ≤ D ∨ t-D ≤ z.re := by
    by_contra! hn
    have hr : z ∈ strip q 0 t := ⟨he.1,by linarith [hn.1],by linarith [hn.2]⟩
    have hs : z ∈ extend A 0 t := by
      have hy : z.im ∈ Complex.im '' A := by rw [ha]; exact abs_lt.mp he.1
      obtain ⟨x,hx,hxy⟩ := hy
      have hd := abs_le.mp (hb x hx)
      refine ⟨z.re-x.re, ⟨by linarith [hn.1,hd.2],by linarith [hn.2,hd.1]⟩, ?_⟩
      have hu : z - ((z.re-x.re:ℝ):ℂ) = x := by
        apply Complex.ext <;> simp [hxy]
      rwa [hu]
    exact hz.elim (fun h => h.2 hr) (fun h => h.2 hs)
  rcases he' with hx | hx
  · left
    rw [mem_ball, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt
      (add_lt_add_of_le_of_lt (abs_le.mpr ⟨he.2.1,hx⟩) he.1)
  · right
    rw [mem_ball, dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact add_lt_add_of_le_of_lt (abs_le.mpr
      ⟨by linarith only [hx],by linarith only [he.2.2]⟩) he.1

theorem corridor_bound (hm : SiteBound S M) (hw : Window A) (ho : IsOpen A)
    (ha : Complex.im '' A = Ioo (-q) q) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ t, |elongated S A t - stripCost S (2*q) t| ≤ C := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hw.bounded
  let D := |R|+1
  have hD : 0 < D := by unfold D; positivity
  have hb (x : ℂ) (hx : x ∈ A) : |x.re| ≤ D :=
    (Complex.abs_re_le_norm x).trans ((hR x hx).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  let K := π*(D+q)^2 + π*(D+q)^2
  refine ⟨(K+K)*M, fun t => ?_⟩
  have he {B : Set ℂ} (hs : B ⊆ ball 0 (D+q) ∪ ball (t:ℂ) (D+q)) :
      volume.real B ≤ K := by
    have hh := (measureReal_mono (μ := volume) hs
      (isBounded_ball.union isBounded_ball).measure_lt_top.ne).trans (measureReal_union_le _ _)
    rwa [area_ball _ (add_nonneg hD.le hq), area_ball _ (add_nonneg hD.le hq)] at hh
  rw [elongated, stripCost, mul_div_cancel_left₀ q two_ne_zero]
  refine (average_abs_sub_le hm (window_extend hw ho _ _) (window_strip _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add
    (he fun _ hz => corridor ha hb hD (Or.inl hz))
    (he fun _ hz => corridor ha hb hD (Or.inr hz))) ((abs_nonneg _).trans (hm 0 ∅))

theorem tendsto_elongated (h : StripEntropy S M) (hw : Window A) (ho : IsOpen A)
    (ha : Complex.im '' A = Ioo (c-q) (c+q)) (hq : 0 ≤ q) :
    Tendsto (fun t => elongated S A t / t) atTop (𝓝 (stripRate S (2*q))) := by
  obtain ⟨C,hC⟩ := corridor_bound h.site (aligned_window hw c) (aligned_open ho c)
    (aligned_height ha) hq
  have ht : Tendsto (fun u => (elongated S A u - stripCost S (2*q) u) / u) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds (x := C) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hu, ← elongated_aligned h.translate hw ho c]
    exact div_le_div_of_nonneg_right (hC u) hu.le
  have hu := tendsto_stripRate h.submod h.translate h.nonneg h.site (mul_nonneg zero_le_two hq)
  simpa only [sub_div, sub_add_cancel, zero_add] using ht.add hu

theorem rounded_rate (h : StripEntropy S M) {n : ℕ} (hn : 2 ≤ n)
    (hr : 0 < r) (hq : r ≤ q) :
    Tendsto (fun t => elongated S (rounded n (side n q r) r) t / t)
      atTop (𝓝 (stripRate S (2*q))) := by
  refine tendsto_elongated h (window_rounded _ _ _) (open_rounded _ _ _)
    (c := r-q) ?_ (hr.le.trans hq)
  rw [projected_width hn hr hq, sub_add_cancel, show r-q-q = r-2*q by ring]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
