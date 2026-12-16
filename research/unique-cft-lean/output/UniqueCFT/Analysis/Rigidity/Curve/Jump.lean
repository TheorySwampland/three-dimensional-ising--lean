module

public import UniqueCFT.Analysis.Rigidity.Curve.Side
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring

/-! The right-hand sign, corrected by the cumulative jumps, is constant
on the real line. Comparing its two tails gives the total signed jump. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial Filter SignType Topology

private def corrected (p : ℝ[X]) (x : ℝ) : ℝ :=
  (signRight x p : ℝ) - ∑ t ∈ p.roots.toFinset, if t ≤ x then jump p t else 0

private theorem correct_left {p : ℝ[X]} (h : p ≠ 0) (x : ℝ) :
    corrected p x =
      (signLeft x p : ℝ) - ∑ t ∈ p.roots.toFinset, if t < x then jump p t else 0 := by
  have hx : (∑ t ∈ p.roots.toFinset, if t = x then jump p t else 0) = jump p x := by
    rw [Finset.sum_ite_eq']
    by_cases he : p.eval x = 0
    · rw [ite_eq_left (Multiset.mem_toFinset.mpr ((mem_roots h).mpr he))]
    · have hl : (p.comp (-X)).eval (-x) ≠ 0 := by simpa using he
      simp [jump, signLeft, signRight_of_eval_ne_zero he, signRight_of_eval_ne_zero hl]
  have hs : (∑ t ∈ p.roots.toFinset, if t ≤ x then jump p t else 0) =
      (∑ t ∈ p.roots.toFinset, if t < x then jump p t else 0) + jump p x := by
    rw [← hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy t x with ht | rfl | ht
    · simp [ht, ht.le, ht.ne]
    · simp
    · simp [ht.not_ge, ht.not_gt, ht.ne']
  rw [corrected, hs, jump]
  ring

private theorem corrected_constant {p : ℝ[X]} (h : p ≠ 0) : IsLocallyConstant (corrected p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ p.roots.toFinset,
      (t < x → t < y) ∧ (x < t → y < t) := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    rcases lt_trichotomy t x with ht | rfl | ht
    · exact (eventually_gt_nhds ht).mono fun _ hy => ⟨fun _ => hy, fun hf => (ht.not_gt hf).elim⟩
    · exact Eventually.of_forall fun _ => ⟨fun hf => (lt_irrefl _ hf).elim,
        fun hf => (lt_irrefl _ hf).elim⟩
    · exact (eventually_lt_nhds ht).mono fun _ hy => ⟨fun hf => (ht.not_gt hf).elim, fun _ => hy⟩
  have hl : ∀ᶠ y in 𝓝[<] x, sign (p.eval y) = signLeft x p := by
    have ht : Tendsto (fun y : ℝ => -y) (𝓝[<] x) (𝓝[>] (-x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using neg_lt_neg hy
    filter_upwards [ht.eventually (eventually_sign_eq_signRight (-x) (p.comp (-X)))] with y hy
    simpa [signLeft] using hy
  filter_upwards [hs, eventually_nhdsWithin_iff.mp hl,
    eventually_nhdsWithin_iff.mp (eventually_sign_eq_signRight x p)] with y hy h₁ h₂
  by_cases hxy : y = x
  · rw [hxy]
  have he : p.eval y ≠ 0 := by
    intro hf
    obtain ⟨h₃, h₄⟩ := hy y (Multiset.mem_toFinset.mpr ((mem_roots h).mpr hf))
    exact ((lt_or_gt_of_ne hxy).elim (fun h' => (lt_irrefl _ (h₃ h'))) (fun h' => (lt_irrefl _ (h₄ h'))))
  rcases (lt_or_gt_of_ne hxy) with hlt | hgt
  · rw [correct_left h x, corrected, signRight_of_eval_ne_zero he, h₁ hlt]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [show t ≤ y ↔ t < x from ⟨fun h' => h'.trans_lt hlt, fun h' => ((hy t ht).1 h').le⟩]
  · rw [corrected, corrected, signRight_of_eval_ne_zero he, h₂ hgt]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [show t ≤ y ↔ t ≤ x from ⟨fun h' => le_of_not_gt fun h'' => h'.not_gt ((hy t ht).2 h''),
      fun h' => h'.trans hgt.le⟩]

private theorem tail_sign (p : ℝ[X]) :
    ∀ᶠ y in atTop, sign (p.eval y) = sign p.leadingCoeff := by
  rcases le_or_gt p.degree 0 with hd | hd
  · rw [eq_C_of_degree_le_zero hd]
    simp
  have hp : p.leadingCoeff ≠ 0 := by
    intro hf
    rw [leadingCoeff_eq_zero.mp hf, degree_zero] at hd
    exact (not_lt_of_ge bot_le) hd
  rcases hp.lt_or_gt with hn | hn
  · filter_upwards [(tendsto_atBot_of_leadingCoeff_nonpos hd hn.le).eventually_lt_atBot 0]
      with y hy
    rw [sign_neg hn, sign_neg hy]
  · filter_upwards [(tendsto_atTop_of_leadingCoeff_nonneg hd hn.le).eventually_gt_atTop 0]
      with y hy
    rw [sign_pos hn, sign_pos hy]

theorem jump_sum (p : ℝ[X]) : (∑ x ∈ p.roots.toFinset, jump p x) =
    (1 - (-1 : ℝ)^p.natDegree) * (sign p.leadingCoeff : ℝ) := by
  by_cases h : p = 0
  · simp [h]
  have hs : ∀ᶠ y in atTop, ∀ t ∈ p.roots.toFinset, -y < t ∧ t < y := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    filter_upwards [eventually_gt_atTop (-t), eventually_gt_atTop t] with y h₁ h₂
    exact ⟨neg_lt.mp h₁, h₂⟩
  obtain ⟨y, hy, ha, hb⟩ := (hs.and ((tail_sign p).and (tail_sign (p.comp (-X))))).exists
  have he : p.eval y ≠ 0 := fun hf =>
    lt_irrefl _ (hy y (Multiset.mem_toFinset.mpr ((mem_roots h).mpr hf))).2
  have hf : p.eval (-y) ≠ 0 := fun hf =>
    lt_irrefl _ (hy (-y) (Multiset.mem_toFinset.mpr ((mem_roots h).mpr hf))).1
  have hr : (∑ t ∈ p.roots.toFinset, if t ≤ y then jump p t else 0) =
      ∑ t ∈ p.roots.toFinset, jump p t :=
    Finset.sum_congr rfl fun t ht => ite_eq_left (hy t ht).2.le
  have hl : (∑ t ∈ p.roots.toFinset, if t ≤ -y then jump p t else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => ite_eq_right (hy t ht).1.not_ge
  have hc := (corrected_constant h).apply_eq_of_preconnectedSpace y (-y)
  rw [corrected, corrected, hr, hl, signRight_of_eval_ne_zero he, signRight_of_eval_ne_zero hf,
    ha, sub_zero] at hc
  rw [eval_comp, eval_neg, eval_X, leadingCoeff_comp (by simp), leadingCoeff_neg,
    leadingCoeff_X, sign_mul, sign_pow, sign_neg (neg_lt_zero.mpr one_pos)] at hb
  rw [hb, SignType.coe_mul, SignType.coe_pow, SignType.coe_neg_one] at hc
  rw [← sub_sub_cancel (sign p.leadingCoeff : ℝ) (∑ x ∈ p.roots.toFinset, jump p x), hc]
  ring

end UniqueCFT.Rigidity.Curve
end
