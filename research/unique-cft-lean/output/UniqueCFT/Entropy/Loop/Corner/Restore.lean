module

public import UniqueCFT.Entropy.Loop.Corner.Recover
public import UniqueCFT.Entropy.Repair.Reverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complement the inward reading after a half-turn. The two choices
of the incoming wing then account for the two terms of the signed
pressure. The exceptional heights have measure zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Set MeasureTheory Filter TwoSided

theorem TwoSided.inside_reverse (S : Finset Site → ℝ) {A B : Set ℂ} {z : ℂ}
    (h : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      (-(z + rotation a (embed i)) ∈ A ↔ z + rotation a (embed i) ∉ B)) :
    inside S A (-z) = inside S Bᶜ z := by
  have he (w : ℂ) : rotation (-1 : Circle) w + 0 = -w := by
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,add_zero]
  have hu := inside_motion (A := {w | -w ∈ A}) (B := A) S (-1) 0
    (fun w => by rw [he]; rfl) z
  rw [he] at hu
  exact hu.trans (integral_congr_ae (h.mono fun _ ha => lower_congr S ha))

namespace Shoulder

variable {S : Finset Site → ℝ} {M R r β γ : ℝ}

private theorem opposed {w : ℂ} (ht : w.im ≠ 0)
    (hl : 0 < w.im → w.re ≠ abscissa R β w.im)
    (hr : 0 < -w.im → -w.re ≠ abscissa r γ (-w.im)) :
    (-w ∈ left R β ↔ w ∉ right R β) ∧ (-w ∈ joint R β r γ ↔ w ∉ joint r γ R β) := by
  simp only [left,right,joint,added,mem_union,mem_ofPred,Complex.neg_im,Complex.neg_re,neg_neg]
  rcases ht.lt_or_gt with ht | ht
  · have hm := hr (neg_pos.mpr ht)
    grind
  have hm := hl ht
  grind

theorem reverse_inside (S : Finset Site → ℝ) (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioo 0 π) (hγ : γ ∈ Ioo 0 π) {z : ℂ} (h₁ : z.im ≠ R) (h₂ : z.im ≠ -r) :
    inside S (left R β) (-z) = inside S (right R β)ᶜ z ∧
    inside S (joint R β r γ) (-z) = inside S (joint r γ R β)ᶜ z := by
  have ht := ae_avoid_line z 0 1 0 (Or.inr one_ne_zero)
  have hl := ae_avoid_edge (z := z) hR hβ.1 hβ.2 (Or.inl rfl) (by simpa only [one_mul] using h₁)
  have hu := ae_avoid_edge (z := z) hr hγ.1 hγ.2 (Or.inr rfl) (by simpa only [neg_one_mul] using h₂)
  have ha : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      let w := z + rotation a (embed i)
      (-w ∈ left R β ↔ w ∉ right R β) ∧ (-w ∈ joint R β r γ ↔ w ∉ joint r γ R β) := by
    filter_upwards [ht,hl,hu] with a ha hb hc i hi
    exact opposed (by simpa only [zero_mul,one_mul,zero_add] using ha i hi)
      (by simpa only [one_mul] using hb i hi) (by simpa only [neg_one_mul] using hc i hi)
  exact ⟨inside_reverse S (ha.mono fun _ h i hi => (h i hi).1),
    inside_reverse S (ha.mono fun _ h i hi => (h i hi).2)⟩

private theorem angle_pi (hb : β ∈ Ioc 0 (1/2:ℝ)) : β ∈ Ioo 0 π :=
  ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩

theorem average_reading (hm : SiteBound S M) (hR : 0 < R) (hr : 0 < r)
    (hb : β ∈ Ioc 0 (1/2:ℝ)) (hg : γ ∈ Ioc 0 (1/2:ℝ)) :
    fromLeft S R β r γ =ᵐ[volume.restrict (Ioi 0)]
      fun y => (innerLeft S R β r γ y + innerRight S r γ R β y)/2 := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne R),ae_restrict_of_ae (volume.ae_ne (-r))]
    with y hy hy'
  have hi : (point R β y).im = y := by simp [point]
  obtain ⟨ha,hj⟩ := reverse_inside S hR hr (angle_pi hb) (angle_pi hg) (z := point R β y)
    (by rwa [hi]) (by rwa [hi])
  rw [reverse_reading S hR hr (angle_pi hb) (angle_pi hg) hy hy',fromRight,
    pressure_inside hm (joint_measurableSet _ _ _ _),pressure_inside hm (right_measurableSet _ _),
    innerLeft,innerRight,ha,hj]
  ring

theorem InnerBalance.average (h : InnerBalance S) (hm : SiteBound S M)
    (hR : 0 < R) (hr : 0 < r) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hg : γ ∈ Ioc 0 (1/2:ℝ)) :
    IntegrableOn (fromLeft S R β r γ) (Ioi 0) ∧
    mixed S R β r γ = ((∫ y in Ioi (0:ℝ), innerLeft S R β r γ y) +
      ∫ y in Ioi (0:ℝ), innerLeft S r γ R β y) / 2 := by
  obtain ⟨hl,_,_⟩ := h R r hR hr β hb γ hg
  obtain ⟨_,hi,he⟩ := h r R hr hR γ hg β hb
  have hu := average_reading hm hR hr hb hg
  refine ⟨(Integrable.div_const (Integrable.add hl hi) 2).congr hu.symm,?_⟩
  rw [mixed,integral_congr_ae hu,integral_div,integral_add hl hi,he]

theorem InnerBalance.balance (h : InnerBalance S) (hm : SiteBound S M) : Balance S (1/2) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have ht : (1/2:ℝ) ∈ Ioc 0 (1/2:ℝ) := ⟨hp,le_rfl⟩
  refine ⟨hp,by linarith only [pi_gt_three],?_,?_,?_⟩
  · exact fun _ _ hR hr _ hb => (h.average hm hR hr hb ht).1
  · intro R r hR hr γ hg
    apply (h.average hm hr hR hg ht).1.congr_fun_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne r),ae_restrict_of_ae (volume.ae_ne (-R))]
      with y hy hy'
    exact reverse_reading S hr hR (angle_pi hg) (angle_pi ht) hy hy'
  intro R r hR hr β hb γ hγ
  have hg : γ ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1.trans_le hγ.1,hγ.2⟩
  rw [←reverse_integral S hr hR (angle_pi hg) (angle_pi hb),
    (h.average hm hR hr hb hg).2,(h.average hm hr hR hg hb).2,add_comm]

end Shoulder
end UniqueCFT.Entropy.Sweep
end
