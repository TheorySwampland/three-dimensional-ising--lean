module

public import UniqueCFT.Entropy.Repair.Tie
public import UniqueCFT.Entropy.Loop.Force

/-! A half-turn followed by complementation reverses a two-shoulder
contact. The open/closed discrepancies at circular and affine edges
have zero probability after orientation averaging. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Set MeasureTheory Filter

namespace TwoSided

theorem lower_congr (S : Finset Site → ℝ) {A B : Set Site}
    (h : ∀ i, i ≠ 0 → (i ∈ A ↔ i ∈ B)) : lower S A = lower S B := by
  have he (W : Finset Site) : observed A W = observed B W := by
    ext i
    simp only [mem_observed]
    exact and_congr_right fun hi => h i hi.1
  simp only [lower, he]

theorem score_congr (S : Finset Site → ℝ) {A B : Set Site}
    (h : ∀ i, i ≠ 0 → (i ∈ A ↔ i ∈ B)) : score S A = score S B := by
  rw [score, score, lower_congr S h,
    lower_congr S (A := Aᶜ) (B := Bᶜ) (fun i hi => not_congr (h i hi))]

theorem pressure_congr (S : Finset Site → ℝ) {A B : Set ℂ} {z : ℂ}
    (h : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      (z + rotation a (embed i) ∈ A ↔ z + rotation a (embed i) ∈ B)) :
    pressure S A z = pressure S B z :=
  integral_congr_ae (h.mono fun _ ha => score_congr S ha)

theorem pressure_reverse (S : Finset Site → ℝ) {A B : Set ℂ} {z : ℂ}
    (h : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      (-(z + rotation a (embed i)) ∈ A ↔ z + rotation a (embed i) ∉ B)) :
    pressure S A (-z) = -pressure S B z := by
  have he (w : ℂ) : rotation (-1 : Circle) w + 0 = -w := by
    simp only [rotation_apply, Circle.coe_neg, Circle.coe_one, neg_one_mul, add_zero]
  have hu := pressure_motion (A := {w | -w ∈ A}) (B := A) S (-1) 0
    (fun w => by rw [he]; rfl) z
  rw [he] at hu
  rw [hu, ← pressure_compl]
  exact pressure_congr S h

end TwoSided

namespace Shoulder

variable {R r β γ η : ℝ}

private theorem switch {w : ℂ} (ht : w.im ≠ 0)
    (hl : 0 < w.im → w.re ≠ abscissa R β w.im)
    (hr : 0 < -w.im → -w.re ≠ abscissa r γ (-w.im)) :
    (-w ∈ left R β ↔ w ∉ right R β) ∧ (-w ∈ joint R β r γ ↔ w ∉ joint r γ R β) := by
  rcases ht.lt_or_gt with h | h
  · have hu := neg_pos.mpr h
    have hv : abscissa r γ (-w.im) < -w.re ↔ ¬ -abscissa r γ (-w.im) < w.re := by
      rw [not_lt, ← neg_le_neg_iff, neg_neg]
      exact ⟨le_of_lt,fun ht => ht.lt_of_ne (hr hu).symm⟩
    simp only [left, right, joint, added, mem_union, mem_ofPred, Complex.neg_im, Complex.neg_re,
      hu.not_gt, hu.le, h.not_ge, h, true_and, false_and, or_false, false_or,
      not_true_eq_false, hv, iff_self, and_self]
  have hu := neg_lt_zero.mpr h
  have hv : w.re < abscissa R β w.im ↔ ¬ abscissa R β w.im < w.re :=
    ⟨fun ht => ht.not_gt, fun ht => (le_of_not_gt ht).lt_of_ne (hl h)⟩
  simp only [left, right, joint, added, mem_union, mem_ofPred, Complex.neg_im, Complex.neg_re,
    hu, hu.not_ge, h.not_gt, h.le, neg_neg, neg_lt_neg_iff, true_and, false_and, or_false,
    false_or, hv, iff_self, and_self]

theorem reverse_pressure (S : Finset Site → ℝ) (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioo 0 π) (hγ : γ ∈ Ioo 0 π) {z : ℂ} (h₁ : z.im ≠ R) (h₂ : z.im ≠ -r) :
    TwoSided.pressure S (left R β) (-z) = -TwoSided.pressure S (right R β) z ∧
    TwoSided.pressure S (joint R β r γ) (-z) =
      -TwoSided.pressure S (joint r γ R β) z := by
  have ht := ae_avoid_line z 0 1 0 (Or.inr one_ne_zero)
  have hl := ae_avoid_edge (z := z) hR hβ.1 hβ.2 (Or.inl rfl) (by simpa only [one_mul] using h₁)
  have hu := ae_avoid_edge (z := z) hr hγ.1 hγ.2 (Or.inr rfl) (by simpa only [neg_one_mul] using h₂)
  have ha : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      let w := z + rotation a (embed i)
      (-w ∈ left R β ↔ w ∉ right R β) ∧ (-w ∈ joint R β r γ ↔ w ∉ joint r γ R β) := by
    filter_upwards [ht, hl, hu] with a ha hb hc i hi
    exact switch (by simpa only [zero_mul, one_mul, zero_add] using ha i hi)
      (by simpa only [one_mul] using hb i hi) (by simpa only [neg_one_mul] using hc i hi)
  exact ⟨TwoSided.pressure_reverse S (ha.mono fun _ h i hi => (h i hi).1),
    TwoSided.pressure_reverse S (ha.mono fun _ h i hi => (h i hi).2)⟩

theorem reverse_reading (S : Finset Site → ℝ) (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioo 0 π) (hγ : γ ∈ Ioo 0 π) {y : ℝ} (hy : y ≠ R) (hy' : y ≠ -r) :
    fromLeft S R β r γ y = fromRight S r γ R β y := by
  have hi : (point R β y).im = y := by simp [point]
  obtain ⟨ha,hb⟩ := reverse_pressure S hR hr hβ hγ (z := point R β y)
    (by rwa [hi]) (by rwa [hi])
  rw [fromLeft, fromRight, ha, hb, neg_sub_neg]

theorem reverse_integral (S : Finset Site → ℝ) (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioo 0 π) (hγ : γ ∈ Ioo 0 π) :
    mixed S R β r γ = ∫ y in Ioi (0 : ℝ), fromRight S r γ R β y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne R), ae_restrict_of_ae (volume.ae_ne (-r))]
    with y hy hy'
  exact reverse_reading S hR hr hβ hγ hy hy'

theorem Balance.symmetric {S : Finset Site → ℝ} (h : Balance S η)
    (hR : 0 < R) (hr : 0 < r) (hβ : β ∈ Ioc 0 η) :
    force S R r β = force S r R β := by
  have hb := show β ∈ Ioo 0 π from ⟨hβ.1, hβ.2.trans_lt h.angle⟩
  rw [force, force, reverse_integral S hR hr hb hb, h.same r R hr hR β hβ β ⟨le_rfl,hβ.2⟩]

end Shoulder
end UniqueCFT.Entropy.Sweep
end
