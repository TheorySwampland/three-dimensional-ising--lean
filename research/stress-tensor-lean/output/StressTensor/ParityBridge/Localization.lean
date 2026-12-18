module

public import StressTensor.Color.Dilation
import StressTensor.Detect.Fold

/-! Localization of a folded word and its product with a sphere state.
There is a common bounded outer ball and a common positive inner hole,
also when the index set is empty. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Coupling UniqueCFT.Radial StressTensor.Cone StressTensor.Separation

variable {n : ℕ} {f : Fin n → RealTest} {μ : FieldLaw}

theorem word_local (c : Fin n → Fin 4) (hf : ∀ i, Probe (f i)) {U : Set (Point 2)}
    (hu : ∀ g x, act g x ∈ U → x ∈ U) (hs : ∀ i, tsupport ⇑(f i) ⊆ U) :
    Measurable[localField U] (word c f) := by
  change Measurable[localField U] (fun ω => word c f ω)
  simp only [word, reading, test, map_sum, map_smul, smul_eq_mul]
  refine Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_sum _ fun g _ => ?_
  exact measurable_const.mul (measurable_eval (image_compact g (hf i).compact)
    (fun x h => hu g x (hs i (image_tsupport g (f i) h))))

theorem word_inside (μ : FieldLaw) (c : Fin n → Fin 4) (hf : ∀ i, Probe (f i)) :
    ∃ R : ℝ, 0 < R ∧ AEStronglyMeasurable[localField (inside R)] (word c f) μ.toMeasure := by
  have h (i : Fin n) : ∀ᶠ R : ℝ in atTop, tsupport ⇑(f i) ⊆ inside R := by
    obtain ⟨r,hr⟩ := (hf i).interior
    filter_upwards [eventually_ge_atTop r] with R hR
    exact fun _ hx => lt_of_lt_of_le (hr hx) hR
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr h)).exists
  refine ⟨R,hr,(word_local c hf ?_ hR).aestronglyMeasurable⟩
  intro g x hx
  simpa only [inside, Set.mem_ofPred_eq, act_radius] using hx

theorem word_outside (μ : FieldLaw) (c : Fin n → Fin 4) (hf : ∀ i, Probe (f i)) :
    ∃ r : ℝ, 0 < r ∧ AEStronglyMeasurable[localField (outside r)] (word c f) μ.toMeasure := by
  have h (i : Fin n) : ∀ᶠ t : ℝ in atTop, tsupport ⇑(f i) ⊆ outside (Real.exp (-t)) := by
    obtain ⟨r,hr,hs⟩ := (hf i).exterior
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hr] with t ht
    exact fun _ hx => lt_trans ht (hs hx)
  obtain ⟨t,ht⟩ := (eventually_all.mpr h).exists
  refine ⟨_,Real.exp_pos (-t),(word_local c hf ?_ ht).aestronglyMeasurable⟩
  intro g x hx
  simpa only [outside, Set.mem_ofPred_eq, act_radius] using hx

theorem state_word_inside (x : Space μ) (c : Fin n → Fin 4) (hf : ∀ i, Probe (f i)) :
    ∃ R : ℝ, 0 < R ∧ AEStronglyMeasurable[localField (inside R)]
      (fun ω => x.val ω * word c f ω) μ.toMeasure := by
  obtain ⟨R,hr,hw⟩ := word_inside μ c hf
  have hx := mem_lpMeas_iff_aestronglyMeasurable.mp (below_inside μ x.property)
  refine ⟨max 1 R,lt_max_of_lt_right hr,?_⟩
  have hm {a b : ℝ} (h : a ≤ b) : inside a ⊆ inside b :=
    fun _ ha => lt_of_lt_of_le ha h
  exact (hx.mono (localField_mono (hm (le_max_left 1 R)))).mul
    (hw.mono (localField_mono (hm (le_max_right 1 R))))

theorem state_word_outside (x : Space μ) (c : Fin n → Fin 4) (hf : ∀ i, Probe (f i)) :
    ∃ r : ℝ, 0 < r ∧ AEStronglyMeasurable[localField (outside r)]
      (fun ω => x.val ω * word c f ω) μ.toMeasure := by
  obtain ⟨r,hr,hw⟩ := word_outside μ c hf
  have hx := mem_lpMeas_iff_aestronglyMeasurable.mp (below_outside μ x.property)
  refine ⟨min 1 r,lt_min one_pos hr,?_⟩
  have hm {a b : ℝ} (h : a ≤ b) : outside b ⊆ outside a :=
    fun _ hb => lt_of_le_of_lt h hb
  exact (hx.mono (localField_mono (hm (min_le_left 1 r)))).mul
    (hw.mono (localField_mono (hm (min_le_right 1 r))))

end StressTensor.ParityBridge
end
