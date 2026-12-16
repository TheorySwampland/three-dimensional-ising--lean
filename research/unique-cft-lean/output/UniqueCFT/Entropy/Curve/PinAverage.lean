module

public import UniqueCFT.Entropy.Curve.Pin

/-! The entropy with a fixed prior is integrable in each physical
window. Both sets of sampled sites range over finite powersets on
the sampling cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set

variable (S : Finset Site → Finset Site → ℝ) {N : ℝ} {P B U V A T : Set ℂ}

def pinValue (N : ℝ) (P A : Set ℂ) (ω : Circle × ℂ) :=
  S (sites ω (magnify N P)) (sites ω (magnify N A))

def pinEntropy (N : ℝ) (P A : Set ℂ) :=
  ∫ ω, pinValue S N P A ω ∂law

theorem pinValue_integrable (hN : 0 < N) (hp : Window P) (ha : Window A) :
    Integrable (pinValue S N P A) law := by
  have hw := hp.magnify hN
  have hv := ha.magnify hN
  obtain ⟨J,hJ⟩ := uniform_box hw.bounded
  obtain ⟨K,hK⟩ := uniform_box hv.bounded
  obtain ⟨C,hC⟩ := ((J.powerset.finite_toSet.prod K.powerset.finite_toSet).image
    (fun p => ‖S p.1 p.2‖)).bddAbove
  have hm : Measurable (pinValue S N P A) :=
    (measurable_of_countable (Function.uncurry S)).comp
      ((measurable_sites hw).prodMk (measurable_sites hv))
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_cell] with ω hω
  exact hC (mem_image_of_mem _ (show
    (sites ω (magnify N P),sites ω (magnify N A)) ∈
      (J.powerset : Set (Finset Site)) ×ˢ (K.powerset : Set (Finset Site)) from
    ⟨Finset.mem_powerset.mpr (hJ ω hω),Finset.mem_powerset.mpr (hK ω hω)⟩))

theorem pinSample_eq (hN : 0 < N) (hb : Window B) (hu : Window U) (hv : Window V)
    (P : Set ℂ) :
    pinSample S N P B U V =
      pinValue S N P (U ∪ B) + pinValue S N P (B ∪ V) -
        pinValue S N P B - pinValue S N P (U ∪ B ∪ V) := by
  have he (A D : Set ℂ) : magnify N (A ∪ D) = magnify N A ∪ magnify N D :=
    image_union _ _ _
  funext ω
  simp only [pinSample,sample,cmi,pinValue,Pi.sub_apply,Pi.add_apply,he,
    sites_union ((hu.magnify hN).union (hb.magnify hN)).bounded (hv.magnify hN).bounded,
    sites_union (hu.magnify hN).bounded (hb.magnify hN).bounded,
    sites_union (hb.magnify hN).bounded (hv.magnify hN).bounded]

theorem pinSample_integrable (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) : Integrable (pinSample S N P B U V) law := by
  rw [pinSample_eq S hN hb hu hv]
  have hi {A : Set ℂ} (ha : Window A) := pinValue_integrable S hN hp ha
  exact (((hi (hu.union hb)).add (hi (hb.union hv))).sub (hi hb)).sub (hi ((hu.union hb).union hv))

theorem pinReading_eq (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) :
    pinReading S N P B U V =
      pinEntropy S N P (U ∪ B) + pinEntropy S N P (B ∪ V) -
        pinEntropy S N P B - pinEntropy S N P (U ∪ B ∪ V) := by
  have hi {A : Set ℂ} (ha : Window A) := pinValue_integrable S hN hp ha
  have hj := (hi (hu.union hb)).add (hi (hb.union hv))
  rw [pinReading,pinSample_eq S hN hb hu hv,integral_sub' (hj.sub (hi hb)) (hi ((hu.union hb).union hv)),
    integral_sub' hj (hi hb),integral_add' (hi (hu.union hb)) (hi (hb.union hv))]
  rfl

theorem readSample_integrable (hN : 0 < N) (hp : Window P) (ha : Window A)
    (ht : Window T) : Integrable (readSample S N P A T) law :=
  (pinValue_integrable S hN hp ha).sub (pinValue_integrable S hN (hp.union ht) ha)

theorem readReading_eq (hN : 0 < N) (hp : Window P) (ha : Window A) (ht : Window T) :
    readReading S N P A T = pinEntropy S N P A - pinEntropy S N (P ∪ T) A :=
  integral_sub (pinValue_integrable S hN hp ha) (pinValue_integrable S hN (hp.union ht) ha)

end UniqueCFT.Entropy.Sweep.Curve
end
