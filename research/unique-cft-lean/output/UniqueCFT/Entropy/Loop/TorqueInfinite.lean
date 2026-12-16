module

public import UniqueCFT.Entropy.Loop.TorqueOuter
public import UniqueCFT.Entropy.Loop.TorqueMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing both height cutoffs. The bulk calculation uses one-sided
conditioning, so the common tilt is taken towards smaller sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M D : ℝ} {f : ℝ → ℝ}
    {U V W X : Set ℝ} {b c : Arm} {q L : ℕ → ℝ}

namespace Arm

theorem Aligned.pointwise (h : Aligned b f) (hu : Applies b U V) (hv : Applies b W X)
    (hs : Submodular S) (hm : SiteBound S M) (hr : ∀ᵐ y, regular f y)
    (hp : Selected b S q L) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => b.diff S f U V W X (q n) (L n) y) atTop
        (𝓝 (b.full S f U V W X y)) := by
  have he : ∀ᵐ y, regular f (b.sign*y) := by
    rcases b.unit with hx | hx
    · simpa only [hx,one_mul] using hr
    simpa only [hx,neg_one_mul] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hr
  filter_upwards [ae_restrict_of_ae he] with y hy
  have ht {A B : Set ℝ} (ha : Applies b A B) :=
    tracer_limit hs hm h.measurable h.bounded ha.active ha.fixed hp.tilt
      (fun n => (hp.slopes n).1) hp.long hy b.start
  exact (ht hu).sub (ht hv)

theorem Aligned.converges (h : Aligned b f) (hu : Applies b U V) (hv : Applies b W X)
    (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hh : Step.HalfBound S D) (hk : 0 ≤ D) (hr : ∀ᵐ y, regular f y)
    (hp : Selected b S q L) :
    IntegrableOn (b.full S f U V W X) (Ioi 0) ∧
    Tendsto (fun n => ∫ y in Ioo 0 (b.start+L n), b.diff S f U V W X (q n) (L n) y)
      atTop (𝓝 (∫ y in Ioi (0:ℝ), b.full S f U V W X y)) := by
  have hm' := (abs_nonneg _).trans (hm 0 ∅)
  have hlo (n : ℕ) (y : ℝ) (_ : 0 < y) (hy : y ≤ b.start+L n/2) :
      |b.diff S f U V W X (q n) (L n) y| ≤ major M D b.start y := by
    rw [major]
    split
    · exact diff_bound hm _ _ _ _ _ _ _ _ _
    next hn => exact h.limit_cost hu hv hs hm he hh hk (lt_of_not_ge hn) hy _
  obtain ⟨hi,ht⟩ := core_convergence h.positive hm' hk hp.long
    (fun n => h.measurable_diff hu hv S (q n) (L n)) (h.pointwise hu hv hs hm hr hp) hlo
  have htail : Tendsto (fun n => ∫ y in Ioc (b.start+L n/2) (b.start+L n),
      b.diff S f U V W X (q n) (L n) y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht' := hp.negligible.const_mul 2
    rw [mul_zero] at ht'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht'
    rw [sub_zero,Real.norm_eq_abs]
    exact h.terminal_bound hu hv hs hm he (hp.slopes n) (hp.lengths n)
  have hh' := ht.add htail
  rw [add_zero] at hh'
  refine ⟨hi,hh'.congr' (Eventually.of_forall fun n => ?_)⟩
  have h₁ := add_pos h.positive (half_pos (hp.lengths n))
  have h₂ := add_le_add_right (half_le_self (hp.lengths n).le) b.start
  have hd : Disjoint (Ioc 0 (b.start+L n/2)) (Ioc (b.start+L n/2) (b.start+L n)) :=
    disjoint_left.mpr fun _ ha hb => hb.1.not_ge ha.2
  rw [←setIntegral_union hd measurableSet_Ioc (h.integrable_diff hu hv hm _ _ _ _)
    (h.integrable_diff hu hv hm _ _ _ _), Ioc_union_Ioc_eq_Ioc h₁.le h₂,
    integral_Ioc_eq_integral_Ioo]

theorem all (b : Arm) : Applies b univ ∅ :=
  ⟨MeasurableSet.univ,MeasurableSet.empty,fun _ _ => ⟨mem_univ _,notMem_empty _⟩⟩

theorem negative (h : b.sign = -1) (ht : 0 < b.start) : Applies b (Iio 0) ∅ := by
  refine ⟨measurableSet_Iio,MeasurableSet.empty,fun x hx => ⟨?_,notMem_empty _⟩⟩
  rw [h,neg_one_mul] at hx
  exact neg_pos.mp (ht.trans hx)

theorem positive (h : b.sign = 1) (ht : 0 < b.start) : Applies b (Ici 0) (Iio 0) := by
  refine ⟨measurableSet_Ici,measurableSet_Iio,fun x hx => ?_⟩
  rw [h,one_mul] at hx
  exact ⟨(ht.trans hx).le,(ht.trans hx).not_gt⟩

end Arm

theorem complete_balance (hs : Submodular S) (ht : TranslationInvariant S)
    (hpos : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (h₀ : S ∅ = 0)
    (he : ExteriorDecay S) (hh : Step.HalfBound S D) (hk : 0 ≤ D)
    (hp : AllPanels S) (hb : b.Aligned f) (hc : c.Aligned f)
    (h₁ : b.sign = -1) (h₂ : c.sign = 1) (h₃ : c.start = b.start)
    (hr : ∀ᵐ y, regular f y) (hr' : ∀ q, ∀ᵐ y, regular (lift f b.start q) y) :
    IntegrableOn (b.full S f (Iio 0) ∅ univ ∅) (Ioi 0) ∧
    IntegrableOn (c.full S f univ ∅ (Ici 0) (Iio 0)) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), b.full S f (Iio 0) ∅ univ ∅ y) =
        ∫ y in Ioi (0:ℝ), c.full S f univ ∅ (Ici 0) (Iio 0) y := by
  obtain ⟨q,L,hq,hL⟩ := select_arms hs ht hm he hp b c
  obtain ⟨hi,hl⟩ := hb.converges (Arm.negative h₁ hb.positive) b.all hs hm he hh hk hr hq
  obtain ⟨hj,hu⟩ := hc.converges c.all (Arm.positive h₂ hc.positive) hs hm he hh hk hr hL
  refine ⟨hi,hj,tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n => ?_)) hu⟩
  obtain ⟨_,_,hC⟩ := hb.bounded.lifted b.start (q n) (b.start+L n)
  have hg := horizontal_balance hs ht hpos hm h₀ (measurable_lift hb.measurable _ _) hC
    (add_pos hb.positive (hq.lengths n)) (regular.untied (hr' _) _ _)
  simpa only [Arm.diff,tracer,horizontal_all,horizontal_low,horizontal_high,h₁,h₂,h₃,
    neg_one_mul,one_mul] using hg

end UniqueCFT.Entropy.Sweep.Flux
end
