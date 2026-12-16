module

public import UniqueCFT.Entropy.Inner.Parameter
import Mathlib.Tactic.Linarith

/-! Positive angular tests bounded by one. The tip test and the
complement of a retained test are genuine masks, so their residual
profiles are antitone in arm length and dominated by the full slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

/-- A measurable test of the acute angle, valued in the unit interval. -/
structure AngleTest (w : ℝ → ℝ) : Prop where
  measurable : Measurable w
  bounds : ∀ θ, 0 ≤ θ → w θ ∈ Icc (0 : ℝ) 1

/-- Retain the two cap tips up to aperture σ. -/
def tipWeight (σ : ℝ) := (Iio σ).indicator (fun _ => (1 : ℝ))

variable {S : Finset Site → ℝ} {c r v σ : ℝ} {w f g : ℝ → ℝ}

theorem unitTest : AngleTest (fun _ => 1) :=
  ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

theorem tipTest (σ : ℝ) : AngleTest (tipWeight σ) := by
  refine ⟨measurable_const.indicator measurableSet_Iio, ?_⟩
  intro t _
  by_cases ht : t ∈ Iio σ
  · rw [tipWeight, indicator_of_mem ht]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [tipWeight, indicator_of_notMem ht]
    exact ⟨le_rfl, zero_le_one⟩

theorem AngleTest.complement (h : AngleTest w) : AngleTest (fun x => 1 - w x) :=
  ⟨measurable_const.sub h.measurable,
    fun _ hx => ⟨sub_nonneg.mpr (h.bounds _ hx).2, sub_le_self _ (h.bounds _ hx).1⟩⟩

theorem AngleTest.mask (h : AngleTest w) : Mask (angleMask w) 1 := by
  have hb (r z) := h.bounds (tipAngle r z) (arccos_nonneg _)
  refine ⟨measurable_angleMask h.measurable, fun t z => (hb t z).1,
    fun t z => (hb t z).2, ?_⟩
  intro t ht z hz
  exact (mul_le_of_le_one_right (div_nonneg (chord_pos hz).le ht.le)
    (sub_le_self _ (hb t z).1)).trans ((div_le_one ht).mpr (chord_le hz))

theorem profileRemainder_bounds (h : StripEntropy S c) (hs : FlipInvariant S) (hr : 0 < r)
    (hw : AngleTest w) (hv : 0 ≤ v) :
    profileRemainder S r w v ∈ Icc 0 (armSlope (relativeContact S r (angleMask w r))) := by
  refine ⟨profileRemainder_nonneg h hs hr hw.mask hv,
    (profileRemainder_antitone h hs hr hw.mask (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      hv hv).trans_eq ?_⟩
  rw [profileRemainder_eq hs h.site hw.mask, angleMean_zero S hr, sub_zero,
    armSlope_angle h hr hw.mask]

theorem profile_residual_nonneg (h : StripEntropy S c) (hr : 0 < r)
    (hv : 0 ≤ v) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π/2)) :
    0 ≤ fullProfile S r θ - capProfile S r v θ := by
  have ht : θ ∈ Ioo 0 π := ⟨hθ.1, hθ.2.trans_le (half_le_self pi_pos.le)⟩
  apply sub_nonneg.mpr
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  apply ge_of_tendsto (capCharge_tendsto h.submod h.site hr ht)
  filter_upwards [eventually_ge_atTop v] with u hu
  exact capCharge_mono h.submod h.site hr ht hv (hv.trans hu) hu

theorem integrable_residual (hb : SiteBound S c) (hw : AngleTest w) (r v : ℝ) :
    IntegrableOn (fun θ => w θ * (fullProfile S r θ - capProfile S r v θ)) (Ioo 0 (π/2)) := by
  simp only [mul_sub]
  exact (integrable_fullProfile hb hw.mask _).sub (integrable_capProfile hb hw.mask _ _)

/-- Any pointwise comparison of angular weights transfers to all finite
extension derivatives. -/
theorem profileRemainder_le (h : StripEntropy S c) (hr : 0 < r)
    (hw : AngleTest w) (hf : AngleTest f) (hg : AngleTest g) {d : ℝ}
    (hle : ∀ θ ∈ Ioo 0 (π/2), w θ ≤ f θ + d * g θ) (hv : 0 ≤ v) :
    profileRemainder S r w v ≤ profileRemainder S r f v + d * profileRemainder S r g v := by
  have hi := integrable_residual h.site hf r v
  have hj := (integrable_residual h.site hg r v).const_mul d
  unfold profileRemainder
  rw [← integral_const_mul, ← integral_add hi hj]
  refine integral_mono_ae (integrable_residual h.site hw r v) (hi.add hj) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simpa only [add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (hle _ hθ) (profile_residual_nonneg h hr hv hθ)

theorem profileRemainder_tip (hσ : σ ≤ π/2) (S : Finset Site → ℝ) (r v : ℝ) :
    profileRemainder S r (tipWeight σ) v =
      ∫ θ in Ioo 0 σ, fullProfile S r θ - capProfile S r v θ := by
  have he : Ioo 0 (π/2) ∩ Iio σ = Ioo 0 σ := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hx.2.trans_le hσ⟩,hx.2⟩⟩
  have h (θ : ℝ) : tipWeight σ θ * (fullProfile S r θ - capProfile S r v θ) =
      (Iio σ).indicator (fun t => fullProfile S r t - capProfile S r v t) θ := by
    by_cases hx : θ ∈ Iio σ <;> simp [tipWeight, hx]
  simp only [profileRemainder, h]
  rw [setIntegral_indicator measurableSet_Iio, he]

end UniqueCFT.Entropy.Sweep.Inner
end
