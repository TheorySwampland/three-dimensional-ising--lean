module

public import UniqueCFT.Entropy.Loop.TorqueLift

/-! The critical row pressure persists when the outer slopes tilt inwards,
the strip grows, and the perturbation tends to zero. The limiting root
may itself sit on a moving outer ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

def source (S : Finset Site → ℝ) (f : ℝ → ℝ) (U V : Set ℝ) (y : ℝ) :=
  inside S (horizontal f U V) (Complex.mk (f y) y)

def tracer (S : Finset Site → ℝ) (f : ℝ → ℝ) (U V : Set ℝ) (T q L y : ℝ) :=
  readAt S (T+L) (lift f T q) (horizontal (lift f T q) U V) y

variable {S : Finset Site → ℝ} {M T y : ℝ} {f : ℝ → ℝ}
    {U V : Set ℝ} {L q : ℕ → ℝ}

theorem tracer_measurable (S : Finset Site → ℝ) (hf : Measurable f) (hu : MeasurableSet U)
    (hv : MeasurableSet V) (T q L : ℝ) : Measurable (tracer S f U V T q L) :=
  measurable_readAt S _ (measurable_lift hf _ _)
    (measurable_horizontal (measurable_lift hf _ _) hu hv)

theorem source_measurable (S : Finset Site → ℝ) (hf : Measurable f)
    (hu : MeasurableSet U) (hv : MeasurableSet V) :
    Measurable (source S f U V) := by
  apply measurable_inside S (K := fun _ => horizontal f U V)
    (measurable_snd (measurable_horizontal hf hu hv))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk measurable_id')

theorem tracer_limit (hs : Submodular S) (hm : SiteBound S M) (hf : Measurable f)
    (hb : locallyBounded f) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ n, 0 < q n) (hL : Tendsto L atTop atTop)
    (hr : regular f y) (T : ℝ) :
    Tendsto (fun n => tracer S f U V T (q n) (L n) y) atTop (𝓝 (source S f U V y)) := by
  let g := fun n => lift f T (q n)
  let z := fun n => Complex.mk (g n y) y
  let B := fun n => horizontal (g n) U V ∩ window (T+L n)
  let w := Complex.mk (f y) y
  have hh n : MeasurableSet (B n) :=
    (measurable_horizontal (measurable_lift hf _ _) hu hv).inter (measurable_window _)
  change Tendsto (fun n => inside S (B n) (z n)) atTop
    (𝓝 (inside S (horizontal f U V) w))
  unfold inside
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · exact fun n => (integrable_lower hm (hh n) (z n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact lower_bound hm _
  filter_upwards [hr] with a ha
  apply converge_lower hs hm
  · filter_upwards [lift_region (T := T) hb hq hp ha] with n hn i hi hh
    exact hh.1.imp_right fun h => ⟨h.1,hn i hi h.2⟩
  intro i _ hi
  have hz : ∀ᶠ n in atTop, |y+(rotation a (embed i)).im| < T + L n :=
    (tendsto_atTop_add_const_left _ T hL).eventually (eventually_gt_atTop _)
  rcases hi with h | ⟨hy,ht⟩
  · exact hz.mono fun _ h' => ⟨Or.inl h,h'⟩
  have ht' : f (y+(rotation a (embed i)).im) < f y+(rotation a (embed i)).re := ht
  filter_upwards [hz, (lift_limit hq f T _).eventually_lt
    ((lift_limit hq f T y).add_const _) ht'] with n hn hn'
  exact ⟨Or.inr ⟨hy,hn'⟩,hn⟩

end UniqueCFT.Entropy.Sweep.Flux
end
