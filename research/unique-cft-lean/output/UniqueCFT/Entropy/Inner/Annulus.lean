module

public import UniqueCFT.Entropy.Inner.Reading

/-! Ordered entrance in a shell of a tube with both centers fixed.
Only the forward half-annulus is charged, so ties elsewhere may be
resolved arbitrarily. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open scoped Classical

/-- Forward half of an annulus centered at s. -/
def capAnnulus (l R s : ℝ) := {z : ℂ | s < z.re ∧ radiusAt z s ∈ Ico l R}

variable {s l R : ℝ} {z : ℂ}

theorem window_capAnnulus (l R s : ℝ) : Window (capAnnulus l R s) := by
  have hm : Measurable (fun z => radiusAt z s) :=
    (measurable_id.sub measurable_const).norm
  refine ⟨(measurableSet_lt measurable_const Complex.measurable_re).inter
    (hm measurableSet_Ico), (show Bornology.IsBounded (ball (s : ℂ) R) from isBounded_ball).subset ?_⟩
  intro z hz
  exact mem_ball.mpr (show dist z (s : ℂ) < R by rw [dist_eq_norm]; exact hz.2.2)

theorem radialTime_annulus (hs : 0 ≤ s) (hz : z ∈ capAnnulus l R s) :
    radialTime s z = radiusAt z s := by
  rw [radialTime, ite_eq_right (hs.trans_lt hz.1).not_ge, ite_eq_left hz.1.le]
  rfl

theorem capAnnulus_subset (hs : 0 ≤ s) (l R : ℝ) :
    capAnnulus l R s ⊆ tube R 0 s \ tube l 0 s := by
  intro z hz
  rw [Set.mem_sdiff, ← radialTime_lt hs, ← radialTime_lt hs, radialTime_annulus hs hz, not_lt]
  exact ⟨hz.2.2, hz.2.1⟩

private theorem annulus_ties (hs : 0 ≤ s) (hz : z ∈ capAnnulus l R s)
    {w : ℂ} (hw : w ≠ 0) :
    {a : Circle | radialTime s (rotation a w + z) = radialTime s z}.Finite := by
  have h₁ : z ≠ 0 := by
    intro he
    have h := hs.trans_lt hz.1
    simp [he] at h
  have h₂ : z - (s : ℂ) ≠ 0 := norm_pos_iff.mp (radiusAt_pos hz.1)
  let r := radialTime s z
  refine ((finite_shift_circle hw h₁ r).union ((finite_shift_circle hw h₂ r).union
    ((finite_shift_line hw z r).union (finite_shift_line hw z (-r))))).subset ?_
  intro a h
  change radialTime s (rotation a w + z) = r at h
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  unfold radialTime at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rwa [← add_sub_assoc]))
  · exact Or.inr (Or.inr (eq_or_eq_neg_of_abs_eq h))

theorem ae_annulus_solo (hs : 0 ≤ s) (l R : ℝ) :
    ∀ᵐ ω ∂law, ∀ i ∈ sites ω (capAnnulus l R s), Solo ω s i := by
  let E := {p : ℂ × ℂ | radialTime s p.2 = radialTime s p.1}
  have he : MeasurableSet E := measurableSet_eq_fun
    (measurable_radialTime.comp (measurable_const.prodMk measurable_snd))
    (measurable_radialTime.comp (measurable_const.prodMk measurable_fst))
  exact ae_distinct_pairs (window_capAnnulus _ _ _) he
    (fun _ hz _ hw => annulus_ties hs hz hw)

variable {ι : Type*} [DecidableEq ι]

/-- The ordered sum may start at an arbitrary initial observation and
retain only a prescribed subset of entries without ties. -/
theorem sum_untied_le {S : Finset ι → ℝ} (h : Submodular S)
    {P A T : Finset ι} (hd : Disjoint A P) (B : Finset ι) (f : ι → ℝ) (ht : T ⊆ A)
    (hf : ∀ i ∈ T, ∀ j, j ≠ i → f j ≠ f i) :
    (∑ i ∈ T, siteGain S P (B ∪ earlier f A i) i) ≤ cmi S P B A := by
  let H := fun C => S (B ∪ C)
  have hH : Submodular H := by
    intro C D
    unfold H
    rw [Finset.union_inter_distrib_left, Finset.union_union_distrib_left]
    exact h _ _
  have he (C : Finset ι) (i : ι) : siteGain H P C i = siteGain S P (B ∪ C) i := by
    simp only [siteGain_eq, increment, H, Finset.union_insert, Finset.union_assoc]
  have h₀ : cmi H P ∅ A = cmi S P B A := by
    simp only [cmi, H, Finset.union_empty, Finset.empty_union, Finset.union_assoc]
    rw [Finset.union_comm B P, Finset.union_left_comm B P]
  rw [← h₀]
  refine le_trans (le_of_eq ?_) (sum_unique_le hH hd f T)
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left ⟨ht hi, hf i hi⟩, he]

open Partition
variable {S : Finset Site → ℝ} {P : Set ℂ} {ω : Circle × ℂ}

/-- Radial increments at the forward cap are paid by the increase
of the mutual information of the entire tube. -/
theorem annulus_sum_le (h : Submodular S) (hP : Window P) (hs : 0 ≤ s) (hl : l ≤ R)
    (hd : Disjoint (tube R 0 s) P)
    (ht : ∀ i ∈ sites ω (capAnnulus l R s), Solo ω s i) :
    (∑ i ∈ sites ω (capAnnulus l R s), siteGain S (sites ω P)
      (sites ω (tube (radialClock ω s i) 0 s)) i) ≤
      sampleInfo S P (tube R 0 s) ω - sampleInfo S P (tube l 0 s) ω := by
  let B := sites ω (tube l 0 s)
  let A := sites ω (tube R 0 s)
  have hB : B ⊆ A := by
    apply sites_mono (window_tube _ _ _).bounded _ ω
    intro z hz
    rw [← radialTime_lt hs] at hz ⊢
    exact hz.trans_le hl
  have hT : sites ω (capAnnulus l R s) ⊆ A \ B := by
    have he := sites_mono ((window_tube R 0 s).sdiff (window_tube l 0 s)).bounded
      (capAnnulus_subset hs l R) ω
    rw [sites_sdiff (window_tube _ _ _).bounded (window_tube _ _ _).bounded] at he
    exact he
  have hD : Disjoint (A \ B) (sites ω P) :=
    (sites_disjoint (window_tube _ _ _) hP hd ω).mono_left Finset.sdiff_subset
  have he : sampleInfo S P (tube R 0 s) ω - sampleInfo S P (tube l 0 s) ω =
      cmi S (sites ω P) B (A \ B) := by
    have eq := cmi_chain S (sites ω P) ∅ B (A \ B)
    rw [Finset.union_sdiff_of_subset hB, Finset.empty_union] at eq
    exact sub_eq_of_eq_add' eq
  rw [he]
  refine le_trans (le_of_eq ?_) (sum_untied_le h hD B (radialClock ω s) hT ht)
  refine Finset.sum_congr rfl fun i hi => ?_
  have he' := (mem_sites (window_capAnnulus l R s).bounded).mp hi
  have hi' : radialClock ω s i ∈ Ico l R := by
    rw [radialClock, radialTime_annulus hs he']
    exact he'.2
  rw [radialHistory hs hi'.2]
  apply congrArg (fun D => siteGain S (sites ω P) D i)
  ext j
  simp only [A, B, earlier, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
    mem_sites (window_tube _ _ _).bounded, ← radialTime_lt hs]
  change _ ∧ radialClock ω s j < radialClock ω s i ↔ _
  by_cases hj : radialTime s (position ω j) < l
  · exact iff_of_true ⟨hj.trans_le hl, hj.trans_le hi'.1⟩ (Or.inl hj)
  · simp only [hj, false_or, not_false_eq_true, and_true]

end UniqueCFT.Entropy.Sweep.Inner
end
