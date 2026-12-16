module

public import UniqueCFT.Entropy.Half.Pressure
public import UniqueCFT.Entropy.Half.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The probe occupies a fixed fraction of the area of the square.
Averaging the paired score there divides the information bound by
an area, yielding the inverse-square factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open MeasureTheory Sweep Set Filter Metric

variable {L : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem area_probe (hL : 0 < L) : volume.real (probe L) = L ^ 2 / 64 := by
  have he : probe L = Complex.measurableEquivRealProd ⁻¹'
      (Ioo (L / 4) (L / 2) ×ˢ Ioo (-(L / 8)) (-(L / 16))) := by
    ext z
    change z.re ∈ Ioo (L / 4) (L / 2) ∧ -z.im ∈ Ioo (L / 16) (L / 8) ↔
      z.re ∈ Ioo (L / 4) (L / 2) ∧ z.im ∈ Ioo (-(L / 8)) (-(L / 16))
    simp only [mem_Ioo]
    exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2],by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2],by linarith [h.1]⟩⟩
  rw [he, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    ← measureReal_def]
  change (volume.prod volume).real (Ioo (L / 4) (L / 2) ×ˢ Ioo (-(L / 8)) (-(L / 16))) = _
  rw [measureReal_prod_prod, Real.volume_real_Ioo, Real.volume_real_Ioo,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private theorem measurable_history (S : Finset Site → ℝ) {K : ℂ → Set ℂ}
    (hw : ∀ z, Window (K z)) (hk : MeasurableSet {q : ℂ × ℂ | q.2 ∈ K q.1}) :
    Measurable (fun p : Circle × ℂ => Repair.score S (K p.2) p.1 p.2) := by
  apply (measurable_of_countable (increment S 0)).comp
  apply measurable_finset_iff.mpr
  intro i
  have hu : Measurable (fun p : Circle × ℂ => (p.2, p.2 + rotation p.1 (embed i))) := by
    simp only [rotation_apply]
    exact measurable_snd.prodMk (measurable_snd.add
      ((Circle.measurable_coe.comp measurable_fst).mul_const _))
  simp only [Repair.mem_env (hw _)]
  apply measurableSet_setOfPred.mp
  exact (measurableSet_setOfPred.mpr (measurable_const (a := (i ≠ 0)))).inter (hu hk)

theorem measurable_reading (S : Finset Site → ℝ) (L : ℝ) :
    Measurable (Function.uncurry (reading S L)) := by
  have hm : Measurable (fun q : ℂ × ℂ => side q.1 q.2) := by
    simp only [side_eq]
    fun_prop
  have hp := measurable_history S (window_past L)
    (show MeasurableSet {q : ℂ × ℂ | q.2 ∈ past L q.1} from
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const).inter
        (measurableSet_le hm measurable_const))
  have hf := measurable_history S (window_future L)
    (show MeasurableSet {q : ℂ × ℂ | q.2 ∈ future L q.1} from
      (measurable_snd (window_chamber L).measurable).inter
        ((measurable_snd (window_square L).measurable.compl).union
          (measurableSet_le measurable_const hm)))
  exact hp.add hf

theorem reading_bound (hb : SiteBound S M) (L : ℝ) (a : Circle) (z : ℂ) :
    |reading S L a z| ≤ M + M :=
  (abs_add_le _ _).trans (add_le_add (Repair.score_bound hb _ _ _) (Repair.score_bound hb _ _ _))

theorem reading_lower (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    {z : ℂ} (hz : z ∈ probe L) :
    TwoSided.pressure S (Step.halfDisk (20 * L)) 0 ≤ ∫ a, reading S L a z ∂orientation := by
  have hi {A : Set ℂ} (hA : Window A) :
      Integrable (fun a => Repair.score S A a z) orientation :=
    Integrable.of_bound ((Repair.measurable_score S hA).comp
      (measurable_id'.prodMk measurable_const)).aestronglyMeasurable M
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.score_bound hb _ _ _)
  rw [← past_pressure hs hb he hz]
  unfold reading
  rw [integral_add (hi (window_past L z)) (hi (window_future L z))]
  exact le_add_of_nonneg_right (future_nonneg hs hb he hz)

theorem average_lower (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    (hL : 0 < L) :
    L ^ 2 / 64 * TwoSided.pressure S (Step.halfDisk (20 * L)) 0 ≤
      ∫ ω, scoreSum (reading S L) (probe L) ω ∂law := by
  have hw := window_probe L
  have hm := measurable_reading S L
  have : IsFiniteMeasure (volume.restrict (probe L)) :=
    isFiniteMeasure_restrict.mpr hw.bounded.measure_lt_top.ne
  have hi : IntegrableOn (fun z => ∫ a, reading S L a z ∂orientation) (probe L) := by
    apply Integrable.of_bound hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (M+M)
    filter_upwards with z
    have ht := norm_integral_le_of_norm_le (μ := orientation)
      (f := fun a => reading S L a z) (integrable_const (M+M))
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact reading_bound hb _ _ _)
    rwa [integral_const, probReal_univ, one_smul] at ht
  rw [integral_scoreSum hm (reading_bound hb L) hw, ← area_probe hL, ← smul_eq_mul,
    ← setIntegral_const]
  exact integral_mono_ae (integrable_const _) hi
    ((ae_restrict_mem hw.measurable).mono fun _ hz => reading_lower hs hb he hz)

theorem half_estimate (hs : Submodular S) (ht : TranslationInvariant S) (hb : SiteBound S M)
    (he : ExteriorDecay S) (hL : 0 < L) {B : ℝ}
    (hu : ∀ ω, sampleGain S L ω ≤ B) :
    L ^ 2 / 64 * TwoSided.pressure S (Step.halfDisk (20 * L)) 0 ≤ B := by
  have hi := integrable_scoreSum (measurable_reading S L) (reading_bound hb L) (window_probe L)
  apply (average_lower hs hb he hL).trans
  exact (integral_mono hi (integrable_const B)
    (fun ω => (sweep hs ht hb he L ω).trans (hu ω))).trans_eq (by simp)

end UniqueCFT.Entropy.Half
end
