module

public import UniqueCFT.Entropy.SweepSample
import Mathlib.MeasureTheory.Group.Integral

/-! Rooting the lattice at each observed site and unfolding the displacement
integral. This gives unit intensity and transfers the entropy increment bound
to a Euclidean area estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
variable {A B : Set ℂ} {S : Finset Site → ℝ} {b : ℝ}

/-- For a fixed orientation the mean sum of any integrable rooted score
is the integral of that score over the window. -/
theorem integral_cell_sum_sites (a : Circle) (ha : Window A) {f : ℂ → ℝ}
    (hf : IntegrableOn f A) :
    (∫ z in cell, ∑ i ∈ sites (a,z) A, f (position (a,z) i)) = ∫ x in A, f x := by
  let g := A.indicator f ∘ rotation a
  have hm : MeasurableEmbedding (rotation a) :=
    (rotation a).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hg : Integrable g :=
    ((rotation a).measurePreserving.integrable_comp_emb hm).mpr
      (hf.integrable_indicator ha.measurable)
  have hu : (∫ x in A, f x) = ∑' i : Site, ∫ z in cell, g (embed i + z) := by
    rw [← integral_indicator ha.measurable, ← (rotation a).measurePreserving.integral_comp hm]
    exact integral_eq_tsum_cell hg
  have hi (i : Site) : Integrable (fun z => g (embed i + z)) := by
    exact ((measurePreserving_add_left volume (embed i)).integrable_comp_emb
      (measurableEmbedding_addLeft _)).mpr hg
  obtain ⟨T,hT⟩ := uniform_box ha.bounded
  have hz (i : Site) (z : ℂ) (hn : i ∉ sites (a,z) A) : g (embed i + z) = 0 :=
    indicator_of_notMem (mt (mem_sites ha.bounded).mpr hn) _
  have hzero (i : Site) (hi : i ∉ T) : (∫ z in cell, g (embed i + z)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_cell] with z h
    exact hz i z (mt (@hT (a,z) h i) hi)
  rw [hu, tsum_eq_sum hzero, ← integral_finsetSum T
    (f := fun i z => g (embed i + z)) (fun i _ => (hi i).integrableOn)]
  apply setIntegral_congr_fun measurableSet_cell
  intro z h
  refine Eq.trans ?_ (Finset.sum_subset (hT (a,z) h) (fun i _ hn => hz i z hn))
  apply Finset.sum_congr rfl
  intro i hi'
  exact (indicator_of_mem ((mem_sites ha.bounded).mp hi') f).symm

theorem integral_cell_card (a : Circle) (ha : Window A) :
    (∫ z in cell, ((sites (a,z) A).card : ℝ)) = volume.real A := by
  have hi : IntegrableOn (fun _ : ℂ => (1 : ℝ)) A :=
    integrableOn_const ha.bounded.measure_lt_top.ne
  simpa [setIntegral_const] using integral_cell_sum_sites a ha hi

/-- The expected number of sites in a window is its Euclidean area. -/
theorem integral_card_sites (ha : Window A) :
    (∫ ω, ((sites ω A).card : ℝ) ∂law) = volume.real A := by
  rw [show (∫ ω, ((sites ω A).card : ℝ) ∂law) =
        average (fun t => t.card) A from rfl, average_eq_iterated _ ha]
  simp only [integral_cell_card _ ha, integral_const, probReal_univ, one_smul]

theorem integral_card_sites_sdiff (ha : Window A) (hb : Window B) :
    (∫ ω, ((sites ω A \ sites ω B).card : ℝ) ∂law) = volume.real (A \ B) := by
  simpa only [sites_sdiff ha.bounded hb.bounded] using integral_card_sites (ha.sdiff hb)

/-- No boundary convention is needed when two versions differ on a null set. -/
theorem sites_ae_eq (ha : Window A) (hb : Window B) (he : A =ᵐ[volume] B) :
    (fun ω => sites ω A) =ᵐ[law] (fun ω => sites ω B) := by
  have h (U : Set ℂ) (hu : Window U) (h0 : volume U = 0) :
      ∀ᵐ ω ∂law, sites ω U = ∅ := by
    have hi := integrable_sites (fun t => (t.card : ℝ)) hu
    have hz := integral_card_sites hu
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hz
    have ht := (integral_eq_zero_iff_of_nonneg (fun _ => Nat.cast_nonneg _) hi).mp hz
    filter_upwards [ht] with ω hp
    simpa using hp
  filter_upwards [h _ (ha.sdiff hb) (ae_eq_set.mp he).1,
      h _ (hb.sdiff ha) (ae_eq_set.mp he).2] with ω hab hba
  rw [sites_sdiff ha.bounded hb.bounded] at hab
  rw [sites_sdiff hb.bounded ha.bounded] at hba
  exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hab) (Finset.sdiff_eq_empty_iff_subset.mp hba)

/-- A local entropy budget gives a Lipschitz bound in symmetric-difference area. -/
theorem average_abs_sub_le (hs : SiteBound S b) (ha : Window A) (hb : Window B) :
    |average S A - average S B| ≤ (volume.real (A \ B) + volume.real (B \ A)) * b := by
  have h1 := integrable_sites S ha
  have h2 := integrable_sites S hb
  have hab := integrable_sites (fun t => (t.card : ℝ)) (ha.sdiff hb)
  have hba := integrable_sites (fun t => (t.card : ℝ)) (hb.sdiff ha)
  unfold average
  rw [← integral_sub h1 h2, ← integral_card_sites (ha.sdiff hb),
    ← integral_card_sites (hb.sdiff ha), ← integral_add hab hba, ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (h1.sub h2).abs ((hab.add hba).mul_const b) ?_)
  intro ω
  simp only [sites_sdiff ha.bounded hb.bounded,
    sites_sdiff hb.bounded ha.bounded]
  exact hs.abs_sub_le _ _

end UniqueCFT.Entropy.Sweep
end
