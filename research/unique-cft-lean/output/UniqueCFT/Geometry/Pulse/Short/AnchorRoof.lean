module

public import UniqueCFT.Geometry.Pulse.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The remote opening may be chosen with a finite piecewise affine
roof, even for a signed continuous remote profile. Use the strict
margin on the closed rectangle to absorb the overestimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Metric

variable {f g : Profile} {A U : Set ℝ} {ε w : ℝ}

/-- A tent majorizing a profile near a specified point, with a bound
on the excess at every point and support inside a prescribed open set. -/
private theorem tall_tent (hc : Continuous f) (hn : 0 ≤ f) (ho : IsOpen U)
    (he : 0 < ε) (z : U) :
    ∃ k : Profile, Roof k ∧ f z < k z ∧ (∀ x, k x ≤ f x + ε) ∧
      (∀ x, 0 < k x → x ∈ U) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds z.property)
  obtain ⟨s,hs,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z.val)) (ε/2) (half_pos he)
  let d := min r s
  let b := f z + ε/2
  let m := b/d
  have hd : 0 < d := lt_min hr hs
  have hb : 0 < b := add_pos_of_nonneg_of_pos (hn _) (half_pos he)
  have hm : 0 < m := div_pos hb hd
  have hz (x : ℝ) (hx : 0 < tent z b m x) : dist x z < d := by
    have hu' := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
    rw [Real.dist_eq]
    by_contra! ht
    have hv := mul_le_mul_of_nonneg_left ht hm.le
    rw [show m*d = b from div_mul_cancel₀ _ hd.ne'] at hv
    exact hu'.not_ge (sub_nonpos.mpr hv)
  refine ⟨tent z b m,Roof.hat hb.le hm,?_,?_,fun x hx => hu
    (mem_ball.mpr ((hz x hx).trans_le (min_le_left _ _)))⟩
  · simpa only [tent,sub_self,abs_zero,mul_zero,sub_zero,max_eq_right hb.le] using
      (lt_add_of_pos_right (f z) (half_pos he))
  intro x
  rcases lt_or_ge 0 (tent z b m x) with hx|hx
  · have ht := hh ((hz x hx).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at ht
    refine max_le (add_nonneg (hn x) he.le) ?_
    exact (sub_le_self _ (mul_nonneg hm.le (abs_nonneg _))).trans
      (show b ≤ f x+ε by unfold b; linarith only [(abs_lt.mp ht).1])
  exact hx.trans (add_nonneg (hn x) he.le)

private theorem finite_majorant {ι : Type*} (k : ι → Profile) (hk : ∀ i, Roof (k i))
    (hn : 0 ≤ f) (he : 0 < ε) (hu : ∀ i x, k i x ≤ f x + ε)
    (hs : ∀ i x, 0 < k i x → x ∈ U) (F : Finset ι) :
    ∃ r, Roof r ∧ (∀ x, r x ≤ f x + ε) ∧ (∀ x, 0 < r x → x ∈ U) ∧
      ∀ i ∈ F, k i ≤ r := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,Roof.zero,fun x => add_nonneg (hn x) he.le,
      fun _ hx => (lt_irrefl _ hx).elim,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨r,hr,h₁,h₂,h₃⟩ := ih
    refine ⟨_,Roof.join (hk i) hr,fun x => max_le (hu i x) (h₁ x),
      fun x hx => (lt_max_iff.mp hx).elim (hs i x) (h₂ x),?_⟩
    intro j hj x
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_max_left _ _
    exact (h₃ _ hj _).trans (le_max_right _ _)

/-- Approximation from above without creating support outside a
specified neighborhood. -/
theorem roof_majorant (hc : Continuous f) (hn : 0 ≤ f) (ha : IsCompact A)
    (ho : IsOpen U) (hi : A ⊆ U) (hf : ∀ x, 0 < f x → x ∈ A)
    (he : 0 < ε) :
    ∃ k : Profile, Roof k ∧ f ≤ k ∧ (∀ x, k x ≤ f x + ε) ∧
      (∀ x, 0 < k x → x ∈ U) := by
  choose k hk hz hu hs using tall_tent hc hn ho he
  let V (z : U) := {x | f x < k z x}
  have hv (z : U) : IsOpen (V z) := isOpen_lt hc (hk z).continuous
  have ht : A ⊆ ⋃ z, V z := fun x hx => mem_iUnion.mpr ⟨⟨x,hi hx⟩,hz ⟨x,hi hx⟩⟩
  obtain ⟨F,hF⟩ := ha.elim_finite_subcover V hv ht
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := finite_majorant k hk hn he hu hs F
  refine ⟨r,hr,?_,h₁,h₂⟩
  intro x
  rcases lt_or_ge 0 (f x) with hx|hx
  · obtain ⟨z,hw⟩ := mem_iUnion.mp (hF (hf x hx))
    obtain ⟨hz',hw⟩ := mem_iUnion.mp hw
    exact (show f x < k z x from hw).le.trans (h₃ z hz' x)
  exact hx.trans (hr.nonneg x)

namespace Remote

variable (h : Remote w g)

include h

theorem supported_majorant (he : 0 < ε) :
    ∃ k, Roof k ∧ (∀ x, 2*|g x| ≤ k x) ∧ (∀ x, k x ≤ 2*|g x| + ε) ∧
      ∀ x, 0 < k x → 2*w < |x| := by
  obtain ⟨R,_,hr⟩ := h.compact
  let A := Icc (-R) R ∩ {x : ℝ | 3*w ≤ |x|}
  have ha : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_id.abs)
  have ho : IsOpen {x : ℝ | 2*w < |x|} :=
    isOpen_lt continuous_const continuous_id.abs
  refine roof_majorant (continuous_const.mul h.continuous.abs)
    (fun _ => mul_nonneg zero_le_two (abs_nonneg _)) ha ho ?_ ?_ he
  · exact fun _ hx => (show 2*w < 3*w by linarith only [h.pos]).trans_le hx.2
  intro x hx
  have hn : g x ≠ 0 := fun h₀ => by simp [h₀] at hx
  exact ⟨abs_le.mp (le_of_not_ge fun hu => hn (hr x hu)),
    le_of_not_ge fun hu => hn (h.flat x hu)⟩

theorem anchor_roof (hf : Inner w f) :
    ∃ k, Roof k ∧ (∀ x, 2*|g x| ≤ k x) ∧ Anchor (-w) w w (w/3) f k := by
  have hw := h.pos
  obtain ⟨ε,he,hε⟩ := h.double_margin
  let e := min ε (w^2)
  have hp : 0 < e := lt_min he (sq_pos_of_pos hw)
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := h.supported_majorant (div_pos (half_pos hp) hw)
  obtain ⟨M,_,hM⟩ := hk.height
  have a := h.anchor hf
  refine ⟨k,hk,h₁,a.pos,a.width,a.depth,a.inner,?_,a.low,⟨M,hM⟩,e/2,half_pos hp,?_⟩
  · intro x hx
    rcases lt_abs.mp (h₃ x hx) with hl|hr
    · exact .inr (by linarith only [hl,hw])
    · exact .inl (by linarith only [hr,hw])
  intro x hx z hz
  have hs : e ≤ Slice.square (0,x,2*|g x|) (plane z) := by
    by_cases hh : g x = 0
    · refine (min_le_right ..).trans ?_
      change z ∈ closure (box w) at hz
      rw [box_closed hw] at hz
      have ht := abs_sub_abs_le_abs_sub x z.re
      have hd : w ≤ |x-z.re| := by linarith only [ht,h₃ x hx,hz.1]
      have hv := pow_le_pow_left₀ hw.le hd 2
      rw [sq_abs] at hv
      simp only [Slice.square,plane,hh,abs_zero,mul_zero]
      exact hv.trans (le_add_of_nonneg_left (mul_self_nonneg _))
    exact (min_le_left ..).trans (hε x (mul_pos two_pos (abs_pos.mpr hh)) z hz)
  change z ∈ closure (box w) at hz
  rw [box_closed hw] at hz
  have hu : (k x - 2*|g x|)*w ≤ e/2 := (le_div_iff₀ hw).mp
    (by linarith only [h₂ x])
  have hv := mul_le_mul_of_nonneg_left hz.2.2 (sub_nonneg.mpr (h₁ x))
  simp only [Slice.square,plane] at hs ⊢
  linarith only [hs,hu,hv]

end Remote
end UniqueCFT.Geometry.Pulse.Short
end
