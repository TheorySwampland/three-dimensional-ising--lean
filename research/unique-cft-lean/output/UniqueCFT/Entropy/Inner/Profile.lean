module

public import UniqueCFT.Entropy.Inner.Unmasked

/-! The complete masked extension law in quarter-circle coordinates:
the residual profile gives the continuous decreasing derivative of the
long-arm reading, while its value at zero is the retained first slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {S : Finset Site → ℝ} {r v c ε θ : ℝ} {w : ℝ → ℝ}

/-- Remaining weighted angular charge at finite relative length. -/
def profileRemainder (S : Finset Site → ℝ) (r : ℝ) (w : ℝ → ℝ) (v : ℝ) :=
  ∫ θ in Ioo 0 (π/2), w θ * (fullProfile S r θ - capProfile S r v θ)

private theorem integrable_quarter {g : ℝ → ℝ}
    (hi : IntegrableOn (fun θ => foldedWeight w θ * g θ) (Ioo 0 π)) :
    IntegrableOn (fun θ => w θ * (2 * g θ)) (Ioo 0 (π/2)) := by
  have hsub : Ioo 0 (π/2) ⊆ Ioo 0 π := Ioo_subset_Ioo_right (half_le_self pi_pos.le)
  refine ((hi.mono_set hsub).const_mul 2).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simp only [foldedWeight_eq w (hsub hθ), min_eq_left (show θ ≤ π-θ by linarith [hθ.2]),
    mul_left_comm]

theorem integrable_capProfile (hb : SiteBound S c) (hm : Mask (angleMask w) ε) (r v : ℝ) :
    IntegrableOn (fun θ => w θ * capProfile S r v θ) (Ioo 0 (π/2)) :=
  integrable_quarter (integrable_charge hb hm r v)

theorem integrable_fullProfile (hb : SiteBound S c) (hm : Mask (angleMask w) ε) (r : ℝ) :
    IntegrableOn (fun θ => w θ * fullProfile S r θ) (Ioo 0 (π/2)) :=
  integrable_quarter (integrable_fullCharge hb hm r)

theorem profileRemainder_eq (hs : FlipInvariant S) (hb : SiteBound S c)
    (hm : Mask (angleMask w) ε) (r v : ℝ) :
    profileRemainder S r w v = fullMean S r w - angleMean S r w v := by
  rw [fullMean_half hs hb hm, angleMean_half hs hb hm,
    ← integral_sub (integrable_fullProfile hb hm _) (integrable_capProfile hb hm _ _)]
  simp only [profileRemainder, mul_sub]

theorem profileRemainder_antitone (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) :
    AntitoneOn (profileRemainder S r w) (Ici 0) := by
  intro x hx y hy hxy
  rw [profileRemainder_eq hs h.site hm, profileRemainder_eq hs h.site hm]
  refine sub_le_sub_left (integral_mono_ae (integrable_charge h.site hm _ _)
    (integrable_charge h.site hm _ _) ?_) _
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_le_mul_of_nonneg_left (capCharge_mono h.submod h.site hr hθ hx hy hxy)
    (hm.nonneg 1 _)

theorem profileRemainder_tendsto (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) :
    Tendsto (profileRemainder S r w) atTop (𝓝 0) := by
  have ht := (angleMean_tendsto h.submod h.site hr hm).const_sub (fullMean S r w)
  rw [sub_self] at ht
  exact ht.congr fun v => (profileRemainder_eq hs h.site hm r v).symm

theorem profileRemainder_nonneg (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) :
    0 ≤ profileRemainder S r w v := by
  apply le_of_tendsto (profileRemainder_tendsto h hs hr hm)
  filter_upwards [eventually_ge_atTop v] with u hu
  exact profileRemainder_antitone h hs hr hm hv (hv.trans hu) hu

theorem profileRemainder_continuousAt (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) :
    ContinuousAt (profileRemainder S r w) v := by
  rw [show profileRemainder S r w = fun t => fullMean S r w - angleMean S r w t from
    funext (profileRemainder_eq hs h.site hm r)]
  exact continuousAt_const.sub (angleMean_continuousAt h.site hr hm hv)

theorem armLimit_profile (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) :
    armLimit (relativeContact S r (angleMask w r)) v =
      ∫ u in Ico 0 v, profileRemainder S r w u := by
  simp only [armLimit_angle h hr hm hv, profileRemainder_eq hs h.site hm]

theorem armLimit_deriv_profile (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) :
    HasDerivWithinAt (armLimit (relativeContact S r (angleMask w r)))
      (profileRemainder S r w v) (Ici 0) v := by
  rw [profileRemainder_eq hs h.site hm]
  exact armLimit_deriv_angle h hr hm hv

theorem armSlope_profile (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) :
    armSlope (relativeContact S r (angleMask w r)) =
      ∫ θ in Ioo 0 (π/2), w θ * fullProfile S r θ :=
  (armSlope_angle h hr hm).trans (fullMean_half hs h.site hm r)

theorem relativeContact_profile (h : StripEntropy S c) (hs : FlipInvariant S)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) {a : ℝ} (ha : 0 ≤ a) :
    relativeContact S r (angleMask w r) a v =
      ∫ u in Ico 0 a, ∫ θ in Ioo 0 (π/2),
        w θ * (capProfile S r (u+v) θ - capProfile S r u θ) := by
  rw [relativeContact_mean h.translate h.site hr hm ha hv]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [angleMean_half hs h.site hm, mul_sub]
  rw [integral_sub (integrable_capProfile h.site hm _ _) (integrable_capProfile h.site hm _ _)]

end UniqueCFT.Entropy.Sweep.Inner
end
