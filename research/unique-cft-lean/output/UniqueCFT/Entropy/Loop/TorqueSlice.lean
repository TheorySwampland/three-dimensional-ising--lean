module

public import UniqueCFT.Entropy.Loop.TorqueOrder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite cut increments on a bounded sweep window. Both contributions
are computed on the same observed set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter

variable {S : Finset Site → ℝ} {M : ℝ} {A B W : Set ℂ} {t : ℂ → ℝ}

theorem Untied.neg (hu : Untied A t) : Untied A (-t) := by
  filter_upwards [hu] with z hz
  filter_upwards [hz] with a ha
  exact fun i hi h => fun he => ha i hi h (neg_injective he)

def cutEntropy (S : Finset Site → ℝ) (W B : Set ℂ) : ℝ :=
  (average S (B ∩ W) + average S (Bᶜ ∩ W)) / 2

def cutPressure (S : Finset Site → ℝ) (W B : Set ℂ) (z : ℂ) : ℝ :=
  (Repair.pressure S (B ∩ W) z - Repair.pressure S (Bᶜ ∩ W) z) / 2

theorem clip_window (hw : Window W) (hb : MeasurableSet B) : Window (B ∩ W) :=
  ⟨hb.inter hw.measurable, hw.bounded.subset inter_subset_right⟩

theorem measurable_pressure_field {D : ℂ → Set ℂ} (S : Finset Site → ℝ)
    (hw : ∀ z, Window (D z)) (hd : MeasurableSet {p : ℂ × ℂ | p.2 ∈ D p.1}) :
    Measurable (fun z => Repair.pressure S (D z) z) :=
  (measurable_score_field S hw hd).stronglyMeasurable.integral_prod_left.measurable

theorem measurable_cutPressure {D : ℂ → Set ℂ} (S : Finset Site → ℝ)
    (hw : Window W) (hd : MeasurableSet {p : ℂ × ℂ | p.2 ∈ D p.1}) :
    Measurable (fun z => cutPressure S W (D z) z) := by
  have hd' (z : ℂ) : MeasurableSet (D z) :=
    (measurable_const.prodMk measurable_id') hd
  exact ((measurable_pressure_field S (fun z => clip_window hw (hd' z))
    (hd.inter (measurable_snd hw.measurable))).sub
      (measurable_pressure_field S (fun z => clip_window hw (hd' z).compl)
        (hd.compl.inter (measurable_snd hw.measurable)))).div_const _

theorem cutPressure_bound (hm : SiteBound S M) (W B : Set ℂ) (z : ℂ) :
    |cutPressure S W B z| ≤ M := by
  unfold cutPressure
  rw [abs_div, abs_of_pos (two_pos : (0:ℝ) < 2), div_le_iff₀ two_pos, mul_two]
  exact (_root_.abs_sub _ _).trans
    (add_le_add (Repair.pressure_bound hm _ _) (Repair.pressure_bound hm _ _))

theorem sweep_clip (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) (hw : Window W) (hi : A ⊆ W) :
    average S ((B ∪ A) ∩ W) - average S (B ∩ W) =
      ∫ z in A, Repair.pressure S (history A B t z ∩ W) z := by
  rw [union_inter_distrib_right, inter_eq_self_of_subset_left hi,
    bounded_sweep hs ht hm ha (clip_window hw hb) (hd.mono_right inter_subset_left) hf hu]
  apply integral_congr_ae
  filter_upwards with z
  have he : history A (B ∩ W) t z = history A B t z ∩ W := by
    rw [history,history,union_inter_distrib_right,inter_eq_self_of_subset_left
      (show {w ∈ A | t w < t z} ⊆ W from fun _ h => hi h.1)]
  rw [he]

theorem sweep_reverse (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) (hw : Window W) (hi : A ⊆ W) :
    average S (Bᶜ ∩ W) - average S ((B ∪ A)ᶜ ∩ W) =
      ∫ z in A, Repair.pressure S ((history A B t z)ᶜ ∩ W) z := by
  have hd' : Disjoint A (B ∪ A)ᶜ :=
    disjoint_compl_right.mono_left subset_union_right
  have he : (B ∪ A)ᶜ ∪ A = Bᶜ := by
    ext z
    have hh : z ∈ A → z ∉ B := fun h => Set.disjoint_left.mp hd h
    simp only [mem_union,mem_compl_iff]
    tauto
  have hl := sweep_clip hs ht hm ha (hb.union ha.measurable).compl hd' hf.neg hu.neg hw hi
  rw [he] at hl
  rw [hl]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  have hu' : MeasurableSet (history A B t z) :=
    hb.union (ha.measurable.inter (measurableSet_lt hf measurable_const))
  have hv : MeasurableSet (history A (B ∪ A)ᶜ (-t) z) :=
    (hb.union ha.measurable).compl.union (ha.measurable.inter
      (measurableSet_lt hf.neg measurable_const))
  apply integral_congr_ae
  filter_upwards [hz] with a h
  apply congrArg (increment S 0)
  ext i
  rw [Repair.mem_env (clip_window hw hv), Repair.mem_env (clip_window hw hu'.compl)]
  refine and_congr_right fun h₀ => and_congr_left fun _ => ?_
  let w := z + rotation a (embed i)
  by_cases hw' : w ∈ A
  · have hno : w ∉ B := Set.disjoint_left.mp hd hw'
    have hne := h i h₀ hw'
    change w ∈ history A (B ∪ A)ᶜ (-t) z ↔ w ∈ (history A B t z)ᶜ
    simp only [history,mem_union,mem_compl_iff,mem_ofPred,hw',hno,Pi.neg_apply]
    exact by grind
  change w ∈ history A (B ∪ A)ᶜ (-t) z ↔ w ∈ (history A B t z)ᶜ
  simp [history,hw']

theorem cut_sweep (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) (hw : Window W) (hi : A ⊆ W) :
    cutEntropy S W (B ∪ A) - cutEntropy S W B =
      ∫ z in A, cutPressure S W (history A B t z) z := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hj {D : ℂ → Set ℂ} (hd : MeasurableSet {p : ℂ × ℂ | p.2 ∈ D p.1}) :
      IntegrableOn (fun z => Repair.pressure S (D z ∩ W) z) A := by
    have hd' (z : ℂ) : MeasurableSet (D z) :=
      (measurable_const.prodMk measurable_id') hd
    exact Integrable.of_bound (measurable_pressure_field S (fun z => clip_window hw (hd' z))
      (hd.inter (measurable_snd hw.measurable))).aestronglyMeasurable M
        (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.pressure_bound hm _ _)
  have hh := measurable_history ha.measurable hb hf
  unfold cutPressure
  rw [integral_div, integral_sub (hj hh) (hj (D := fun z => (history A B t z)ᶜ) hh.compl),
    ← sweep_clip hs ht hm ha hb hd hf hu hw hi, ← sweep_reverse hs ht hm ha hb hd hf hu hw hi]
  unfold cutEntropy
  ring

end UniqueCFT.Entropy.Sweep.TwoSided
end
