module

public import UniqueCFT.Entropy.Loop.TorqueEqual
public import UniqueCFT.Entropy.Repair.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the two outer rays into the conditioning region by a small
positive tilt. After recentering at a fixed row, wrong-side sites can
only lie in a fixed bounded box. Null ties then remove them all. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M T y : ℝ} {f : ℝ → ℝ}
    {U V : Set ℝ} {L q : ℕ → ℝ}

def factor (T y : ℝ) := max (|y|-T) 0

def lift (f : ℝ → ℝ) (T q y : ℝ) := f y + q * factor T y

def regular (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
    f (y + (rotation a (embed i)).im) ≠ f y + (rotation a (embed i)).re

def locallyBounded (f : ℝ → ℝ) : Prop :=
  ∀ Y, ∃ C, 0 < C ∧ ∀ y, |y| < Y → |f y| < C

theorem measurable_lift (hf : Measurable f) (T q : ℝ) : Measurable (lift f T q) := by
  have hm : Continuous (factor T) := by unfold factor; fun_prop
  exact hf.add (hm.measurable.const_mul _)

theorem locallyBounded.lifted (h : locallyBounded f) (T q : ℝ) : locallyBounded (lift f T q) := by
  intro Y
  obtain ⟨C,hc,hu⟩ := h Y
  refine ⟨C+|q| *(|Y|+|T|), by positivity,?_⟩
  intro z hz
  apply (abs_add_le _ _).trans_lt
  have hn : 0 ≤ factor T z := le_max_right _ _
  rw [abs_mul,abs_of_nonneg hn]
  refine add_lt_add_of_lt_of_le (hu _ hz) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact max_le (by linarith only [hz,le_abs_self Y,neg_le_abs T]) (by positivity)

theorem regular.untied (h : ∀ᵐ y, regular f y) (U : Set ℝ) (Y : ℝ) :
    Untied (active f U Y) (clock f) := by
  have he : ∀ᵐ z : ℂ, regular f z.im :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [ae_restrict_of_ae he] with z hz
  filter_upwards [hz] with a ha i hi _
  intro he'
  apply ha i hi
  simp only [clock,Complex.add_im,Complex.add_re] at he'
  linarith only [he']

theorem converge_lower {X : ℕ → Set Site} {A : Set Site}
    (hs : Submodular S) (hm : SiteBound S M)
    (hl : ∀ᶠ n in atTop, ∀ i : Site, i ≠ 0 → i ∈ X n → i ∈ A)
    (hh : ∀ i : Site, i ≠ 0 → i ∈ A → ∀ᶠ n in atTop, i ∈ X n) :
    Tendsto (fun n => lower S (X n)) atTop (𝓝 (lower S A)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hl] with n hn
    have he : lower S (X n) = lower S (X n ∩ A) :=
      lower_congr S fun i hi => ⟨fun h => ⟨h,hn i hi h⟩, And.left⟩
    rw [he]
    exact hb.trans_le (lower_antitone hs hm inter_subset_right)
  intro b hb
  obtain ⟨W,hW⟩ := ((tendsto_lower hs hm A).eventually (eventually_lt_nhds hb)).exists
  have hu : ∀ᶠ n in atTop, observed A W ⊆ observed (X n) W := by
    apply (eventually_all_finset _).mpr
    intro i hi
    obtain ⟨hi,ha⟩ := (mem_observed _ _ _).mp hi
    exact (hh _ hi.1 ha).mono fun _ h => (mem_observed _ _ _).mpr ⟨hi,h⟩
  filter_upwards [hu] with n hn
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_lower hs hm (X n)) ?_) hW
  filter_upwards [eventually_ge_atTop W] with U hU
  exact hs.increment_antitone (hn.trans (observed_mono Subset.rfl hU)) (observed_ne _ _)

theorem lift_limit (hq : Tendsto q atTop (𝓝 0)) (f : ℝ → ℝ) (T y : ℝ) :
    Tendsto (fun n => lift f T (q n) y) atTop (𝓝 (f y)) := by
  simpa only [lift,zero_mul,add_zero] using (hq.mul_const (factor T y)).const_add (f y)

theorem lift_region {T : ℝ} (hb : locallyBounded f) (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ n, 0 < q n) {a : Circle}
    (ha : ∀ i : Site, i ≠ 0 →
      f (y + (rotation a (embed i)).im) ≠ f y + (rotation a (embed i)).re) :
    ∀ᶠ n in atTop, ∀ i : Site, i ≠ 0 →
      lift f T (q n) (y + (rotation a (embed i)).im) <
        lift f T (q n) y + (rotation a (embed i)).re →
      f (y + (rotation a (embed i)).im) < f y + (rotation a (embed i)).re := by
  obtain ⟨C,hc,hu⟩ := hb (|y|+1)
  have hv := abs_lt.mp (hu y (by linarith))
  let W := box (2*C+1+2*|y|)
  have h : ∀ᶠ n in atTop, ∀ i ∈ W, i ≠ 0 →
      lift f T (q n) (y + (rotation a (embed i)).im) <
        lift f T (q n) y + (rotation a (embed i)).re →
      f (y + (rotation a (embed i)).im) < f y + (rotation a (embed i)).re := by
    apply (eventually_all_finset W).mpr
    intro i _
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    rcases (ha i hi).lt_or_gt with h | h
    · exact Eventually.of_forall fun _ _ _ => h
    exact ((lift_limit hq f T y).add_const _ |>.eventually_lt (lift_limit hq f T _) h).mono
      fun _ hn _ hv => (hn.not_gt hv).elim
  filter_upwards [h,(hq.mul_const (factor T y)).eventually_lt_const
    (by rw [zero_mul]; exact zero_lt_one)] with n hn hn'
  intro i hi hi'
  let z := rotation a (embed i)
  by_contra! hn''
  apply (hn i ?_ hi hi').not_ge hn''
  change f y + z.re ≤ f (y+z.im) at hn''
  change f (y+z.im)+q n * factor T (y+z.im) < f y + q n * factor T y + z.re at hi'
  have hh : factor T (y+z.im) < factor T y := by
    apply lt_of_mul_lt_mul_left _ (hp n).le
    linarith only [hi',hn'']
  have hz : |y+z.im| < |y| := by
    by_contra! hle
    exact hh.not_ge (max_le_max (sub_le_sub_right hle T) le_rfl)
  have hw := abs_lt.mp (hu (y+z.im) (by linarith))
  have h₁ : |z.re| ≤ 2*C+1 := by
    have hpos := mul_nonneg (hp n).le (show 0 ≤ factor T (y+z.im) from le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith only [hw.1,hw.2,hv.1,hv.2,hi',hn'',hn',hpos]
  have h₂ : |z.im| ≤ 2*|y| := by
    have hh := abs_lt.mp hz
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,le_abs_self y,neg_le_abs y]
  apply mem_box_of_norm_le
  exact (LinearIsometryEquiv.norm_map (rotation a) (embed i)).symm.trans_le
    ((Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h₁ h₂))

end UniqueCFT.Entropy.Sweep.Flux
end
