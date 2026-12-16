module

public import UniqueCFT.Entropy.Inner.Clock

/-! Weighted contributions from the entering cap. The angular mask is
a function of the actual root position and is not symmetrized. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

section Measurable

variable {α : Type*} [MeasurableSpace α] {ω : α → Circle × ℂ} {r a b : α → ℝ}

theorem measurable_tube_sites (hω : Measurable ω) (hr : Measurable r)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => sites (ω x) (tube (r x) (a x) (b x))) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_sites (window_tube _ _ _).bounded, mem_tube]
  have hp := (measurable_position i).comp hω
  have hre := Complex.measurable_re.comp hp
  have him := Complex.measurable_im.comp hp
  have hc : Measurable (fun x => chord (r x) (position (ω x) i).im) :=
    Real.continuous_sqrt.measurable.comp ((hr.pow_const 2).sub (him.pow_const 2))
  apply measurableSet_setOfPred.mp
  exact (measurableSet_lt (continuous_abs.measurable.comp him) hr).inter
    ((measurableSet_lt (ha.sub hc) hre).inter (measurableSet_lt hre (hb.add hc)))

theorem measurable_wing_sites (hω : Measurable ω) (hr : Measurable r)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => sites (ω x) (wing (r x) (a x) (b x))) := by
  simp only [wing, sites_sdiff (window_tube _ _ _).bounded isBounded_ball]
  have hd : Measurable (fun x => sites (ω x) (ball 0 (r x))) := by
    simpa only [tube_singleton, Complex.ofReal_zero] using
      measurable_tube_sites hω hr (measurable_const (a := (0 : ℝ)))
        (measurable_const (a := (0 : ℝ)))
  exact (measurable_of_countable (fun p : Finset Site × Finset Site => p.1 \ p.2)).comp
    ((measurable_tube_sites hω hr ha hb).prodMk hd)

theorem measurable_capHistory (hω : Measurable ω) (hr : Measurable r) (i : Site) :
    Measurable (fun x => capHistory (r x) (ω x) i) := by
  have hp := (measurable_position i).comp hω
  have hm : Measurable (fun x => arrival (r x) (ω x) i) :=
    (Complex.measurable_re.comp hp).sub
      (Real.continuous_sqrt.measurable.comp ((hr.pow_const 2).sub
        ((Complex.measurable_im.comp hp).pow_const 2)))
  exact measurable_tube_sites hω hr measurable_const hm

theorem measurable_site_sum {s : α → Finset Site} (hs : Measurable s)
    {f : α → Site → ℝ} (hf : ∀ i, Measurable fun x => f x i) :
    Measurable (fun x => ∑ i ∈ s x, f x i) := by
  have hm : Measurable (fun p : α × Finset Site => ∑ i ∈ p.2, f p.1 i) :=
    measurable_from_prod_countable_left fun S => Finset.measurable_fun_sum S (fun i _ => hf i)
  exact hm.comp (measurable_id.prodMk hs)

theorem measurable_siteGain (S : Finset Site → ℝ) {P B : α → Finset Site}
    (hP : Measurable P) (hB : Measurable B) (i : Site) :
    Measurable (fun x => siteGain S (P x) (B x) i) :=
  (measurable_of_countable (fun p : Finset Site × Finset Site => siteGain S p.1 p.2 i)).comp
    (hP.prodMk hB)

end Measurable

/-- Cap contribution tested against a fixed probe, before lattice averaging. -/
def capReading (S : Finset Site → ℝ) (P : Set ℂ) (r v : ℝ) (m : ℂ → ℝ)
    (ω : Circle × ℂ) : ℝ :=
  ∑ i ∈ sites ω (wing r 0 v), m (position ω i) *
    siteGain S (sites ω P) (capHistory r ω i) i

/-- A weighted contact at radii and lengths in lattice units. -/
def weightedContact (S : Finset Site → ℝ) (r u v : ℝ) (m : ℂ → ℝ) : ℝ :=
  ∫ ω, capReading S (wing r (-u) 0) r v m ω ∂law

variable {S : Finset Site → ℝ} {P : Set ℂ} {b r u v : ℝ} {m : ℂ → ℝ}

theorem measurable_capReading (S : Finset Site → ℝ) (hP : Window P)
    (r v : ℝ) (hm : Measurable m) : Measurable (capReading S P r v m) := by
  unfold capReading
  refine measurable_site_sum (measurable_sites (window_wing _ _ _)) fun i => ?_
  exact (hm.comp (measurable_position i)).mul (measurable_siteGain _ (measurable_sites hP)
    (measurable_capHistory measurable_id measurable_const i) i)

theorem integrable_capReading (hb : SiteBound S b) (hP : Window P)
    (r v : ℝ) (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1) :
    Integrable (capReading S P r v m) law := by
  refine (integrable_sites (fun s => (s.card : ℝ) * (2*b)) (window_wing r 0 v)).mono'
    (measurable_capReading S hP r v hm).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [capReading, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm' _)).trans (siteGain_abs hb _ _ _)

theorem capReading_nonneg (h : Submodular S) (hP : Window P)
    (hd : Disjoint (wing r 0 v) P) (hm : ∀ z, 0 ≤ m z) (ω : Circle × ℂ) :
    0 ≤ capReading S P r v m ω := by
  have he := sites_disjoint (window_wing _ _ _) hP hd ω
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hm _) (siteGain_nonneg h
    (Finset.disjoint_left.mp he hi))

theorem weightedContact_nonneg (h : Submodular S) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : ∀ z, 0 ≤ m z) (r : ℝ) :
    0 ≤ weightedContact S r u v m :=
  integral_nonneg (capReading_nonneg h (window_wing _ _ _) (wing_disjoint r hu hv).symm hm)

/-- Retaining the entire angular range recovers the original contact,
with no boundary correction. -/
theorem weightedContact_one (S : Finset Site → ℝ) (r u v : ℝ) :
    weightedContact S r u v (fun _ => 1) = contact S r u v := by
  rw [weightedContact, contact_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_arrival_inj r v] with ω hω
  simpa only [capReading, one_mul] using cap_sum_contact S u hω

end UniqueCFT.Entropy.Sweep.Inner
end
