module

public import UniqueCFT.Entropy.Inner.Probe

/-! The radial sweep pays every uniquely ordered contribution of the
moving cap. Any other roots, including radial ties away from that cap,
are discarded using positivity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Partition
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

/-- Keep only the sites for which the predecessor set is independent
of the choice of an ordering within each clock fiber. -/
theorem sum_unique_le {S : Finset ι → ℝ} (h : Submodular S) {P A : Finset ι}
    (hd : Disjoint A P) (f : ι → ℝ) (T : Finset ι) :
    (∑ i ∈ T, if i ∈ A ∧ (∀ j, j ≠ i → f j ≠ f i) then
      siteGain S P (earlier f A i) i else 0) ≤ cmi S P ∅ A := by
  obtain ⟨H, hH, he⟩ := exists_sweep_order f A
  have hsum : (∑ i ∈ A, siteGain S P (H i) i) = cmi S P ∅ A := by
    have e₀ := he S ∅
    simp only [Finset.empty_union] at e₀
    have h₁ := he S P
    simp only [siteGain_eq, Finset.sum_sub_distrib, Finset.union_comm (H _) P,
      ← e₀, ← h₁, cmi, Finset.union_empty, Finset.empty_union]
    ring
  have hn (i : ι) (hi : i ∈ A) : 0 ≤ siteGain S P (H i) i :=
    siteGain_nonneg h (Finset.disjoint_left.mp hd hi)
  rw [← hsum, ← Finset.sum_filter]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show T.filter (fun i => i ∈ A ∧ (∀ j, j ≠ i → f j ≠ f i)) ⊆ A from
      fun _ hi => (Finset.mem_filter.mp hi).2.1)
    (fun i hi _ => hn i hi))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_, hi, hs⟩ := Finset.mem_filter.mp hi
  have eq : H i = earlier f A i := by
    refine Finset.Subset.antisymm ?_ (hH i hi).1
    intro j hj
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ((hH i hi).2 hj)
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp hm
    exact Finset.mem_filter.mpr ⟨ha, lt_of_le_of_ne hl (hs j hne)⟩
  rw [eq]

/-- Radial entrance time of one fixed site in a tube of length s. -/
def radialClock (ω : Circle × ℂ) (s : ℝ) (i : Site) : ℝ :=
  radialTime s (position ω i)

/-- A radial root independent of any convention for ties. -/
def Solo (ω : Circle × ℂ) (s : ℝ) (i : Site) : Prop :=
  ∀ j, j ≠ i → radialClock ω s j ≠ radialClock ω s i

/-- The rooted probe fee evaluated when the growing tube first reaches i. -/
def radialGain (S : Finset Site → ℝ) (P : Set ℂ) (ω : Circle × ℂ) (R s : ℝ) (i : Site) :=
  if radialClock ω s i < R ∧ Solo ω s i then
    siteGain S (sites ω P) (sites ω (tube (radialClock ω s i) 0 s)) i
  else 0

variable {S : Finset Site → ℝ} {R s r v b : ℝ} {P : Set ℂ} {ω : Circle × ℂ} {i : Site}

theorem radialHistory (hs : 0 ≤ s) (hi : radialClock ω s i < R) :
    sites ω (tube (radialClock ω s i) 0 s) = earlier (radialClock ω s) (sites ω (tube R 0 s)) i := by
  ext j
  rw [earlier, Finset.mem_filter, mem_sites (window_tube _ _ _).bounded,
    mem_sites (window_tube _ _ _).bounded, ← radialTime_lt hs, ← radialTime_lt hs]
  exact ⟨fun h => ⟨h.trans hi, h⟩, fun h => h.2⟩

theorem radialGain_nonneg (h : Submodular S) (hP : Window P)
    (hd : Disjoint (tube R 0 s) P) (hs : 0 ≤ s) (ω : Circle × ℂ) (i : Site) :
    0 ≤ radialGain S P ω R s i := by
  unfold radialGain
  split
  · next hi =>
    exact siteGain_nonneg h (Finset.disjoint_left.mp
      (sites_disjoint (window_tube _ _ _) hP hd ω)
      ((mem_sites (window_tube _ _ _).bounded).mpr ((radialTime_lt hs).mp hi.1)))
  · exact le_rfl

theorem radialGain_abs (hb : SiteBound S b) (P : Set ℂ) (ω : Circle × ℂ) (R s : ℝ) (i : Site) :
    |radialGain S P ω R s i| ≤ 2*b := by
  unfold radialGain
  split
  · exact siteGain_abs hb _ _ _
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb i ∅))

/-- The radial sum of any collection of untied roots is bounded by the
full probe information. The probe need not be a single window component. -/
theorem radial_sum_le (h : Submodular S) (hP : Window P)
    (hd : Disjoint (tube R 0 s) P) (hs : 0 ≤ s) (ω : Circle × ℂ) (T : Finset Site) :
    (∑ i ∈ T, radialGain S P ω R s i) ≤ sampleInfo S P (tube R 0 s) ω := by
  refine le_trans ?_ (sum_unique_le h (sites_disjoint (window_tube _ _ _) hP hd ω)
    (radialClock ω s) T)
  refine Finset.sum_le_sum fun i _ => ?_
  have he : i ∈ sites ω (tube R 0 s) ↔ radialClock ω s i < R :=
    (mem_sites (window_tube _ _ _).bounded).trans (radialTime_lt hs).symm
  have he' : (i ∈ sites ω (tube R 0 s) ∧
      (∀ j, j ≠ i → radialClock ω s j ≠ radialClock ω s i)) ↔
      radialClock ω s i < R ∧ Solo ω s i := and_congr he Iff.rfl
  rw [radialGain]
  by_cases hi : radialClock ω s i < R ∧ Solo ω s i
  · rw [ite_eq_left hi, ite_eq_left (he'.mpr hi), radialHistory hs hi.1]
  · rw [ite_eq_right hi, ite_eq_right (mt he'.mp hi)]

theorem ae_solo_cap (r v : ℝ) :
    ∀ᵐ ω ∂law, ∀ i ∈ sites ω (wing r 0 v), Solo ω (arrival r ω i) i := by
  filter_upwards [ae_radial_unique r v] with ω he
  intro i hi j hj
  have hh : radialClock ω (arrival r ω i) i = r :=
    cap_time_radial (entry_time hi).1 (entry_time hi).2.1
  rw [hh]
  exact he i hi j hj

end UniqueCFT.Entropy.Sweep.Inner
end
