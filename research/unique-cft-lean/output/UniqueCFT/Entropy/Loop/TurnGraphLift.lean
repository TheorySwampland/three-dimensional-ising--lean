module

public import UniqueCFT.Entropy.Loop.TurnGraph
public import UniqueCFT.Entropy.Loop.TorqueTail
import Mathlib.Tactic.Linarith

/-! Outside the fixed central band the lifted graph lies on two
straight lines. Inside, the original pair of circular edges suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Filter MeasureTheory

theorem curve_regular_lifted {R β r γ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hβ : β ∈ Ioc 0 (1/2)) (hγ : γ ∈ Ioc 0 (1/2)) (T q : ℝ) (hT : R+r ≤ T) :
    ∀ᵐ y, Flux.regular (Flux.lift (curve R β r γ) T q) y := by
  filter_upwards [volume.ae_ne (-R),volume.ae_ne r] with y hy hy'
  let z := Complex.mk (Flux.lift (curve R β r γ) T q y) y
  have hl := ae_avoid_edge (z := z) hR hβ.1 (by linarith only [hβ.2,two_le_pi])
    (d := -1) (.inr rfl) (by simpa only [z,neg_one_mul] using hy)
  have hu := ae_avoid_edge (z := z) hr hγ.1 (by linarith only [hγ.2,two_le_pi])
    (d := 1) (.inl rfl) (by simpa only [z,one_mul] using hy')
  have h₁ := ae_avoid_line z (sin β) (q*sin β - cos β) (-rise R β - q*sin β*T)
    (.inl (Fillet.axis_angle_sin hβ).ne')
  have h₂ := ae_avoid_line z (sin γ) (-cos γ - q*sin γ) (rise r γ - q*sin γ*T)
    (.inl (Fillet.axis_angle_sin hγ).ne')
  filter_upwards [hl,hu,ae_avoid_line z 0 1 0 (.inr one_ne_zero),h₁,h₂]
    with v hv hw hh hv' hw' i hi
  let w := z + rotation v (embed i)
  have hn : w.im ≠ 0 := by simpa only [zero_mul,one_mul,zero_add] using hh i hi
  change Flux.lift (curve R β r γ) T q w.im ≠ w.re
  rw [Flux.lift,Flux.factor,curve]
  rcases hn.lt_or_gt with h|h
  · rw [ite_eq_left h,abs_of_neg h]
    rcases le_or_gt (-w.im) T with ht|ht
    · rw [max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]
      have hh' : -w.re ≠ abscissa R β (-w.im) := by
        simpa only [neg_one_mul] using hv i hi (by rw [neg_one_mul]; exact neg_pos.mpr h)
      exact fun he => hh' (by rw [←he,neg_neg])
    rw [max_eq_left (sub_nonneg.mpr ht.le)]
    intro he
    have hx := Fillet.abscissa_tail R hβ
      (show rise R β < -w.im by linarith only [ht,hT,hR,hr,quarter_rise hR hβ])
    apply hv' i hi
    change sin β * w.re + (q*sin β - cos β) * w.im = _
    rw [←he]
    linarith only [hx]
  rw [ite_eq_right h.not_gt,abs_of_pos h]
  rcases le_or_gt w.im T with ht|ht
  · rw [max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]
    have hh' : w.re ≠ abscissa r γ w.im := by
      simpa only [one_mul] using hw i hi (by rw [one_mul]; exact h)
    exact hh'.symm
  rw [max_eq_left (sub_nonneg.mpr ht.le)]
  intro he
  have hx := Fillet.abscissa_tail r hγ
    (show rise r γ < w.im by linarith only [ht,hT,hR,hr,quarter_rise hr hγ])
  apply hw' i hi
  change sin γ * w.re + (-cos γ - q*sin γ) * w.im = _
  rw [←he]
  linarith only [hx]

end UniqueCFT.Entropy.Sweep.Shoulder
end
