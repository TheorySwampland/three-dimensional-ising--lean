module

public import UniqueCFT.Entropy.Loop.Turn.Reading
public import UniqueCFT.Entropy.Loop.Turn.Area
public import UniqueCFT.Entropy.Loop.Turn.Horizontal
public import UniqueCFT.Entropy.Loop.Turn.Velocity
public import UniqueCFT.Entropy.Loop.Turn.Price
import Mathlib.Tactic.Linarith

/-! The finite panel pays for a fixed fraction of the larger radius
times the entire incoming force, up to the straight ray beyond that
radius. No regularity of a point pressure is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory Filter Panel

variable {R δ u M K D : ℝ} {S : Finset Site → ℝ}

theorem Range.passage (h : Range R δ) : Passage R δ := by
  have hc (x : ℝ) (hx : x ∈ Ioo 0 (64*R)) :
      ContinuousOn (fun t => roof R t x) (Icc 0 δ) :=
    fun _ ht => (roof_derivative h ht hx).continuousAt.continuousWithinAt
  refine ⟨h,hc,fun x hx => ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc _ hx)
  intro t ht
  rw [(roof_derivative h (interior_subset ht) hx).deriv]
  exact vel_pos h (interior_subset ht) hx

theorem shell_gain (h : Passage R δ)
    (hs : StripEntropy S M) (he : ExteriorDecay S) (hb : Balance S (1/2))
    (hh : Step.HalfBound S K) (hk : 0 ≤ K)
    (hd : Budget S (Chart.aperture 2) D) (hu : 0 < u) :
    δ * (R/2 * force S R u (1/16) - 32*K*(1+log (2+R/2))) ≤ D*(1+log (2+64*R)) := by
  obtain ⟨C,hC,hv⟩ := vel_bound h.toRange
  obtain ⟨hi,hj,hh'⟩ := h.area (measurable_vel R)
    (fun _ hx _ ht => roof_derivative h.toRange ht hx)
    ⟨C,hC,fun _ ht _ hx => ⟨(vel_pos h.toRange ht hx).le,hv _ ht _ hx⟩⟩
    (h.measurable_reading S) ⟨M+M,h.reading_bound hs.site⟩
  have hp := h.reading_price hs.submod hs.translate hs.site hd
  rw [hh'] at hp
  apply le_trans _ hp
  let c := R/2 * force S R u (1/16) - 32*K*(1+log (2+R/2))
  have hc : δ * c = ∫ _t in Ioo 0 δ, c := by
    rw [setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left h.width.le,smul_eq_mul]
  rw [hc]
  apply integral_mono_ae (integrable_const c) hj
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  have ha := h.angle ht'
  have hF := hb.integrable_left hs.submod hs.site ha.1 hu ha.fillet ha.fillet
  exact (near_force h.toRange hs he hb hh hk hu ht').trans
    (h.horizontal ht' hF (fun _ _ => fromLeft_nonneg hs.submod hs.site _ _ _ _ _)
      (fun _ hx => h.reading_nonneg hs.submod hs.site he ht hx) (hi t ht)
      (fun _ hy hx => h.reading_dominates hs.submod hs.site he ht hu hy hx))

theorem one_force_bound (h : Range R δ) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Balance S (1/2)) (hh : Step.HalfBound S K) (hk : 0 ≤ K)
    (hd : Budget S (Chart.aperture 2) D) (hD : 0 ≤ D) (hu : 0 < u) (hur : u ≤ R) :
    (R+u) * force S R u (1/16) ≤ priceConstant K D δ * (1+log (2+R+u))^2 :=
  price_compare hk hD h.width h.positive hu hur (nonneg hs.submod hs.site _ _ _)
    (shell_gain h.passage hs he hb hh hk hd hu)

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
