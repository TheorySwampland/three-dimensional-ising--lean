module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Chords with possibly infinite initial right slope

An affine correction gives equal endpoint values. Its minimum and maximum
may therefore be chosen away from the right endpoint. Passing to one-sided
differences there compares chords with the extended right slopes, even
when the derivative at the initial point is infinite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Set Filter Topology
open scoped ENNReal

def quotient (A : ℝ → ℝ) (x h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((A (x+h) - A x)/h)

variable {a b : ℝ} {A : ℝ → ℝ} {p : ℝ → ℝ≥0∞}

private theorem min_before (hab : a < b) (hc : ContinuousOn A (Icc a b)) (he : A a = A b) :
    ∃ x ∈ Ico a b, ∀ y ∈ Icc a b, A x ≤ A y := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  rcases hx.2.eq_or_lt with hx' | hx'
  · subst x
    exact ⟨a, ⟨le_rfl,hab⟩, fun _ hy => he.le.trans (hm hy)⟩
  exact ⟨x, ⟨hx.1,hx'⟩, fun _ hy => hm hy⟩

theorem chord_point (hab : a < b) (hc : ContinuousOn A (Icc a b)) :
    ∃ x ∈ Ico a b, ∀ᶠ s : ℝ in 𝓝[>] 0,
      (A b-A a)/(b-a) ≤ (A (x+s)-A x)/s ∧ x+s ∈ Icc a b := by
  let r := (A b-A a)/(b-a)
  let K (x : ℝ) := A x - r*(x-a)
  have hk : ContinuousOn K (Icc a b) :=
    hc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have he : K a = K b := by
    simp only [K, r, sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    abel
  obtain ⟨x,hx,hm⟩ := min_before hab hk he
  refine ⟨x,hx,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx.2))] with s hs hs'
  change 0 < s at hs
  change s < b-x at hs'
  have hxs : x+s ∈ Icc a b := ⟨hx.1.trans (le_add_of_nonneg_right hs.le), by linarith only [hs']⟩
  refine ⟨(le_div_iff₀ hs).mpr ?_, hxs⟩
  have h := hm _ hxs
  unfold K r at h
  linarith only [h]

theorem chord_bounds (hab : a < b) (hc : ContinuousOn A (Icc a b))
    (hp : AntitoneOn p (Icc a b))
    (hq : ∀ x ∈ Ico a b, Tendsto (quotient A x) (𝓝[>] 0) (𝓝 (p x))) :
    p b ≤ ENNReal.ofReal ((A b-A a)/(b-a)) ∧
      ENNReal.ofReal ((A b-A a)/(b-a)) ≤ p a := by
  constructor
  · obtain ⟨x,hx,h⟩ := chord_point hab hc.neg
    refine (hp (Ico_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2.le).trans
      (le_of_tendsto (hq x hx) ?_)
    filter_upwards [h] with s hs
    apply ENNReal.ofReal_le_ofReal
    have he := hs.1
    simp only [Pi.neg_apply, neg_sub_neg, ← neg_sub (A b), ← neg_sub (A (x + s)), neg_div] at he
    exact neg_le_neg_iff.mp he
  · obtain ⟨x,hx,h⟩ := chord_point hab hc
    refine le_trans (le_of_tendsto_of_tendsto tendsto_const_nhds (hq x hx) ?_)
      (hp (left_mem_Icc.mpr hab.le) (Ico_subset_Icc_self hx) hx.1)
    exact h.mono fun _ hs => ENNReal.ofReal_le_ofReal hs.1

variable {B : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

theorem chord_compare_finite (hab : a < b) (hc : ContinuousOn A (Icc a b))
    (hd : ContinuousOn B (Icc a b)) (hm : MonotoneOn A (Icc a b))
    (hp : ∀ x ∈ Ico a b, Tendsto (quotient A x) (𝓝[>] 0) (𝓝 (p x)))
    (hq : ∀ x ∈ Ico a b, Tendsto (quotient B x) (𝓝[>] 0) (𝓝 (q x)))
    (hf : ∀ x ∈ Ico a b, p x ≠ ⊤) (hle : ∀ x ∈ Ico a b, q x ≤ p x) :
    B b-B a ≤ A b-A a := by
  obtain ⟨x,hx,h⟩ := chord_point hab (hd.sub hc)
  by_contra! hlt
  let r := ((B b-A b)-(B a-A a))/(b-a)
  have hr : 0 < r := div_pos (by linarith only [hlt]) (sub_pos.mpr hab)
  have he : ENNReal.ofReal r + p x ≤ q x := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := ENNReal.ofReal r)).add (hp x hx)) (hq x hx)
    filter_upwards [h,self_mem_nhdsWithin] with s hs hs'
    change 0 < s at hs'
    have hp' := hm (Ico_subset_Icc_self hx) hs.2 (le_add_of_nonneg_right hs'.le)
    change ENNReal.ofReal r + quotient A x s ≤ quotient B x s
    rw [quotient, quotient, ← ENNReal.ofReal_add hr.le
      (div_nonneg (sub_nonneg.mpr hp') hs'.le)]
    apply ENNReal.ofReal_le_ofReal
    have hl : r ≤ ((B (x+s)-A (x+s))-(B x-A x))/s := hs.1
    rw [← le_sub_iff_add_le, ← sub_div, show B (x+s)-B x-(A (x+s)-A x) =
      (B (x+s)-A (x+s))-(B x-A x) by ring]
    exact hl
  have hz := (ENNReal.add_le_add_iff_right (hf x hx)).mp
    ((he.trans (hle x hx)).trans_eq (zero_add _).symm)
  exact (ENNReal.ofReal_pos.mpr hr).not_ge hz

theorem chord_compare (hab : a < b) (hc : ContinuousOn A (Icc a b))
    (hd : ContinuousOn B (Icc a b)) (hm : MonotoneOn A (Icc a b))
    (ha : AntitoneOn p (Icc a b))
    (hp : ∀ x ∈ Ico a b, Tendsto (quotient A x) (𝓝[>] 0) (𝓝 (p x)))
    (hq : ∀ x ∈ Ico a b, Tendsto (quotient B x) (𝓝[>] 0) (𝓝 (q x)))
    (hle : ∀ x ∈ Ico a b, q x ≤ p x) : B b-B a ≤ A b-A a := by
  have hf (t : ℝ) (ht : t ∈ Ioc a b) : p t ≠ ⊤ := by
    have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h := chord_bounds ht.1 (hc.mono hi) (ha.mono hi)
      (fun x hx => hp x ⟨hx.1, hx.2.trans_le ht.2⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.1
  have ht : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
    rw [nhdsWithin_Icc_eq_nhdsGE hab]
    exact nhdsWithin_mono _ Ioi_subset_Ici_self
  have hA := (hc a (left_mem_Icc.mpr hab.le)).tendsto.mono_left ht
  have hB := (hd a (left_mem_Icc.mpr hab.le)).tendsto.mono_left ht
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hB) (tendsto_const_nhds.sub hA) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with t hat htb
  change a < t at hat
  change t < b at htb
  have hi : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat.le
  have hj : Ico t b ⊆ Ico a b := Ico_subset_Ico_left hat.le
  exact chord_compare_finite htb (hc.mono hi) (hd.mono hi) (hm.mono hi)
    (fun x hx => hp x (hj hx)) (fun x hx => hq x (hj hx))
    (fun x hx => hf x ⟨hat.trans_le hx.1, hx.2.le⟩) (fun x hx => hle x (hj hx))

end UniqueCFT.Entropy.Pressure
end
