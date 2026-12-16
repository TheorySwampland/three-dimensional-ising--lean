module

public import UniqueCFT.Entropy.SweepCell
public import UniqueCFT.Entropy.Submodular
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases

/-! Sampling bounded Borel sets with a uniformly rotated and translated
square lattice. All regions in a sample use the very same lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Bornology Filter

/-- A region on which the random lattice induces a finite observable. -/
structure Window (A : Set ℂ) : Prop where
  measurable : MeasurableSet A
  bounded : IsBounded A

variable {A B : Set ℂ}

theorem Window.union (ha : Window A) (hb : Window B) : Window (A ∪ B) :=
  ⟨ha.measurable.union hb.measurable, ha.bounded.union hb.bounded⟩

theorem Window.inter (ha : Window A) (hb : Window B) : Window (A ∩ B) :=
  ⟨ha.measurable.inter hb.measurable, ha.bounded.subset inter_subset_left⟩

theorem Window.sdiff (ha : Window A) (hb : Window B) : Window (A \ B) :=
  ⟨ha.measurable.diff hb.measurable, ha.bounded.subset sdiff_subset⟩

/-- The embedding of this sample into the plane. -/
def position (ω : Circle × ℂ) (i : Site) : ℂ := rotation ω.1 (embed i + ω.2)

theorem measurable_position (i : Site) : Measurable (fun ω => position ω i) :=
  (Circle.measurable_coe.comp measurable_fst).mul (measurable_const.add measurable_snd)

/-- A finite square covering all sites with embedded norm at most R. -/
def box (R : ℝ) : Finset Site := Finset.Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋)

theorem mem_box_of_norm_le {i : Site} {R : ℝ} (h : ‖embed i‖ ≤ R) : i ∈ box R := by
  have hi (k : Fin 2) : |(i k : ℝ)| ≤ R := by
    fin_cases k
    · simpa using (Complex.abs_re_le_norm (embed i)).trans h
    · simpa using (Complex.abs_im_le_norm (embed i)).trans h
  apply Finset.mem_Icc.mpr
  constructor
  · intro k
    apply neg_le.mp
    apply Int.le_floor.mpr
    rw [Int.cast_neg]
    exact neg_le.mp (abs_le.mp (hi k)).1
  · exact fun k => Int.le_floor.mpr (abs_le.mp (hi k)).2

theorem mem_box_of_position {ω : Circle × ℂ} {i : Site} {R M : ℝ}
    (h : ‖position ω i‖ ≤ R) (hω : ‖ω.2‖ ≤ M) : i ∈ box (R + M) := by
  rw [position, LinearIsometryEquiv.norm_map] at h
  apply mem_box_of_norm_le
  have ht := norm_sub_le (embed i + ω.2) ω.2
  rw [add_sub_cancel_right] at ht
  exact ht.trans (add_le_add h hω)

theorem finite_sites (hA : IsBounded A) (ω : Circle × ℂ) :
    (position ω ⁻¹' A).Finite := by
  obtain ⟨R,hR⟩ := hA.exists_norm_le
  exact (box (R + ‖ω.2‖)).finite_toSet.subset
    (fun _ hi => mem_box_of_position (hR _ hi) le_rfl)

open Classical in
/-- All sites meeting a region. Only bounded windows are used below. -/
def sites (ω : Circle × ℂ) (A : Set ℂ) : Finset Site :=
  if h : IsBounded A then (finite_sites h ω).toFinset else ∅

theorem mem_sites (hA : IsBounded A) {ω : Circle × ℂ} {i : Site} :
    i ∈ sites ω A ↔ position ω i ∈ A := by
  classical
  rw [sites, dite_eq_left hA]
  exact (finite_sites hA ω).mem_toFinset

theorem measurable_sites (hA : Window A) : Measurable (fun ω => sites ω A) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_sites hA.bounded]
  exact measurableSet_setOfPred.mp (hA.measurable.preimage (measurable_position i))

theorem sites_union (ha : IsBounded A) (hb : IsBounded B) (ω : Circle × ℂ) :
    sites ω (A ∪ B) = sites ω A ∪ sites ω B := by
  ext i
  rw [mem_sites (ha.union hb), mem_union, Finset.mem_union, mem_sites ha, mem_sites hb]

theorem sites_inter (ha : IsBounded A) (hb : IsBounded B) (ω : Circle × ℂ) :
    sites ω (A ∩ B) = sites ω A ∩ sites ω B := by
  ext i
  rw [mem_sites (ha.subset inter_subset_left), mem_inter_iff,
    Finset.mem_inter, mem_sites ha, mem_sites hb]

theorem sites_sdiff (ha : IsBounded A) (hb : IsBounded B) (ω : Circle × ℂ) :
    sites ω (A \ B) = sites ω A \ sites ω B := by
  ext i
  rw [mem_sites (ha.subset sdiff_subset), Set.mem_sdiff, Finset.mem_sdiff, mem_sites ha, mem_sites hb]

theorem sites_mono (hb : IsBounded B) (hab : A ⊆ B) (ω : Circle × ℂ) :
    sites ω A ⊆ sites ω B :=
  fun _ hi => (mem_sites hb).mpr (hab ((mem_sites (hb.subset hab)).mp hi))

theorem ae_mem_cell : ∀ᵐ ω ∂law, ω.2 ∈ cell :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_cell)

theorem uniform_box (ha : IsBounded A) :
    ∃ T : Finset Site, ∀ ω : Circle × ℂ, ω.2 ∈ cell → sites ω A ⊆ T := by
  obtain ⟨R,hR⟩ := ha.exists_norm_le
  refine ⟨box (R + 2), ?_⟩
  intro ω hω i hi
  exact mem_box_of_position (hR _ ((mem_sites ha).mp hi)) (norm_le_two_of_mem_cell hω)

/-- For fixed windows, every observable of the random finite set is integrable.
No global cardinality or sign hypothesis on the observable is needed. -/
theorem integrable_sites (S : Finset Site → ℝ) (ha : Window A) :
    Integrable (fun ω => S (sites ω A)) law := by
  obtain ⟨T,hT⟩ := uniform_box ha.bounded
  obtain ⟨C,hC⟩ := (T.powerset.finite_toSet.image (fun t => ‖S t‖)).bddAbove
  refine Integrable.of_bound
    ((measurable_of_countable S).comp (measurable_sites ha)).aestronglyMeasurable C ?_
  filter_upwards [ae_mem_cell] with ω hω
  exact hC (mem_image_of_mem _ (Finset.mem_powerset.mpr (hT ω hω)))

/-- The entropy averaged over rotations and displacements. -/
def average (S : Finset Site → ℝ) (A : Set ℂ) : ℝ :=
  ∫ ω, S (sites ω A) ∂law

theorem average_eq_iterated (S : Finset Site → ℝ) (ha : Window A) :
    average S A = ∫ a, ∫ z in cell, S (sites (a,z) A) ∂volume ∂orientation :=
  integral_prod _ (integrable_sites S ha)

theorem average_nonneg {S : Finset Site → ℝ} (hs : ∀ t, 0 ≤ S t) (A : Set ℂ) :
    0 ≤ average S A := integral_nonneg (fun _ => hs _)

/-- Shared sampling preserves strong subadditivity. -/
theorem average_submodular {S : Finset Site → ℝ} (hs : Submodular S)
    (ha : Window A) (hb : Window B) :
    average S (A ∩ B) + average S (A ∪ B) ≤ average S A + average S B := by
  unfold average
  have hi := integrable_sites S (ha.inter hb)
  have hu := integrable_sites S (ha.union hb)
  have h1 := integrable_sites S ha
  have h2 := integrable_sites S hb
  rw [← integral_add hi hu, ← integral_add h1 h2]
  apply integral_mono (hi.add hu) (h1.add h2)
  intro ω
  simp only [Pi.add_apply, sites_union ha.bounded hb.bounded, sites_inter ha.bounded hb.bounded]
  exact hs _ _

end UniqueCFT.Entropy.Sweep
end
