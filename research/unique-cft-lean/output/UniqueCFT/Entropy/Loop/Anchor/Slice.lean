module

public import UniqueCFT.Entropy.Loop.Anchor.Span
public import UniqueCFT.Entropy.Loop.Anchor.Reading
public import UniqueCFT.Entropy.Loop.Anchor.Parameter
public import UniqueCFT.Entropy.Loop.Anchor.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pressure loss on an entire fixed-sum radius slice is paid by
one pair of tangent disks. The Jacobian factor is uniform across the
prescribed angular band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory Geometry Filter Bend

variable {g : Bend} {r s ε β N : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem mass_nonneg (g : Bend) (hs : Submodular S) (hm : SiteBound S M)
    (N β : ℝ) (hr : 0 < r) : 0 ≤ g.mass S N β r :=
  integral_nonneg fun _ => mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg N) hr.le) (sub_nonneg.mpr (cos_le_one _)))
    (g.price_nonneg hs hm _)

theorem speed_integrable (g : Bend) (hm : SiteBound S M) (N β r : ℝ) :
    IntegrableOn (fun φ => N^2*r*g.speed φ*g.price S (g.tip (N*r) φ)) (Ioo 0 (β/2)) := by
  have hc : Continuous (fun φ => N^2*r*g.speed φ) := by unfold speed; fun_prop
  apply (g.tip_integrable hm (N*r) β).bdd_mul (c := |N^2*r| * 2)
    hc.measurable.aestronglyMeasurable
  refine .of_forall fun φ => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ g.speed φ from sub_nonneg.mpr (cos_le_one _))]
  exact mul_le_mul_of_nonneg_left
    (by unfold speed; linarith only [neg_one_le_cos (g.α-φ)]) (abs_nonneg _)

namespace Band

variable (h : Band ε β)
include h

theorem charged (hg : g.Opening β) (hs : Submodular S) (hm : SiteBound S M)
    (N : ℝ) (hr : 0 < r) :
    N^2*r * (∫ φ in Ioo 0 (β/2), g.price S (g.tip (N*r) φ)) * rate ε ≤
      g.mass S N β r := by
  rw [←integral_const_mul,←integral_mul_const]
  apply integral_mono_ae (((g.tip_integrable hm _ _).const_mul (N^2*r)).mul_const _)
    (speed_integrable g hm N β r)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.speed hg hφ) (mul_nonneg (sq_nonneg _) hr.le))
    (g.price_nonneg hs hm _)

theorem pointwise (hg : g.Opening β) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hd : ExteriorDecay S) (hn : 0 < N) (he : g.T = N*s)
    (h₁ : s ∈ Icc 1 4) (h₂ : r ∈ Ioo (s/4) (3*s/4)) :
    amount S N β (s,r) ≤ 2/rate ε * g.mass S N β r := by
  have hr : 0 < r := by linarith only [h₁.1,h₂.1]
  have hp := rate_pos h.pos h.small
  by_cases hz : (s,r) ∈ sector
  · have ht : g.T = N*(s-r)+N*r := by rw [he]; ring
    have hb := hg.anchor hs hf hd hn hr hz.2.2 ht (scaled_interval hn he h₂)
    rw [amount,indicator_of_mem hz]
    refine hb.trans ?_
    rw [sub_add_cancel,← mul_assoc]
    have hx : s * (β/2) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h₁.2 h.positive.le,h.small_angle]
    have hi := h.charged hg hs.submod hs.site N hr
    have hv : 0 ≤ N^2*r * ∫ φ in Ioo 0 (β/2), g.price S (g.tip (N*r) φ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hr.le) (integral_nonneg (fun _ => g.price_nonneg hs.submod hs.site _))
    refine (mul_le_mul_of_nonneg_right hx hv).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi zero_le_two
  rw [amount,indicator_of_notMem hz]
  exact mul_nonneg (div_nonneg zero_le_two hp.le) (mass_nonneg g hs.submod hs.site N β hr)

theorem slice (hg : g.Opening β) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hd : ExteriorDecay S) (hn : 0 < N) (he : g.T = N*s)
    (h₁ : s ∈ Icc 1 4) :
    (∫ r in Ioo (s/4) (3*s/4), amount S N β (s,r)) ≤
      2/rate ε * exchange S g.active g.plate (g.flip g.plate) := by
  obtain ⟨hi,hv⟩ := hg.area_integral hn he hs.submod hs.translate hs.site hd
  have hp := div_nonneg zero_le_two (rate_pos h.pos h.small).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hp)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => amount_nonneg _ _ _ _)
    (hi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr =>
      h.pointwise hg hs hf hd hn he h₁ hr)

end Band
end UniqueCFT.Entropy.Sweep.Anchor
end
