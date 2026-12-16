module

public import UniqueCFT.Entropy.Loop.ForceFinite
public import UniqueCFT.Entropy.SweepOrder

/-! Exact finite-volume sweep on an arbitrary bounded active set, with
a fixed conditioning region. A tie at one root is resolved after the
orientation average, before discarding the averaging window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ} {t : ℂ → ℝ}

def Untied (A : Set ℂ) (t : ℂ → ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict A, ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
    z + rotation a (embed i) ∈ A → t (z + rotation a (embed i)) ≠ t z

def history (A B : Set ℂ) (t : ℂ → ℝ) (z : ℂ) : Set ℂ :=
  B ∪ {w ∈ A | t w < t z}

def historyWithTies (A B : Set ℂ) (t : ℂ → ℝ) (z : ℂ) : Set ℂ :=
  B ∪ {w ∈ A | t w ≤ t z}

theorem measurable_history (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ht : Measurable t) : MeasurableSet {p : ℂ × ℂ | p.2 ∈ history A B t p.1} :=
  (measurable_snd hb).union ((measurable_snd ha).inter
    (measurableSet_lt (ht.comp measurable_snd) (ht.comp measurable_fst)))

theorem window_history (ha : Window A) (hb : Window B) (ht : Measurable t) (z : ℂ) :
    Window (history A B t z) :=
  hb.union ⟨ha.measurable.inter (measurableSet_lt ht measurable_const),
    ha.bounded.subset (fun _ h => h.1)⟩

theorem window_historyWithTies (ha : Window A) (hb : Window B) (ht : Measurable t) (z : ℂ) :
    Window (historyWithTies A B t z) :=
  hb.union ⟨ha.measurable.inter (measurableSet_le ht measurable_const),
    ha.bounded.subset (fun _ h => h.1)⟩

theorem measurable_score_field {D : ℂ → Set ℂ} (S : Finset Site → ℝ)
    (hw : ∀ z, Window (D z)) (hd : MeasurableSet {p : ℂ × ℂ | p.2 ∈ D p.1}) :
    Measurable (Function.uncurry fun a z => Repair.score S (D z) a z) := by
  apply (measurable_of_countable (increment S 0)).comp
  apply measurable_finset_iff.mpr
  intro i
  have hu : Measurable (fun p : Circle × ℂ => (p.2, p.2 + rotation p.1 (embed i))) := by
    simp only [rotation_apply]
    exact measurable_snd.prodMk (measurable_snd.add (Circle.measurable_coe.comp
      measurable_fst |>.mul_const _))
  simp only [Repair.mem_env (hw _)]
  apply measurableSet_setOfPred.mp
  exact (measurableSet_setOfPred.mpr (measurable_const (a := (i ≠ 0)))).inter (hu hd)

theorem scores_field {D : ℂ → Set ℂ} (hs : TranslationInvariant S)
    (hw : ∀ z, Window (D z)) (A : Set ℂ) (ω : Circle × ℂ) :
    scoreSum (fun a z => Repair.score S (D z) a z) A ω =
      ∑ i ∈ sites ω A, increment S i ((sites ω (D (position ω i))).erase i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Repair.shift_env (hw _)]
  simpa only [Repair.score, zero_add] using
    (hs.increment_add i 0 (Repair.environment (D (position ω i)) ω.1 (position ω i))).symm

theorem sweep_sums (hs : Submodular S) (ht : TranslationInvariant S)
    (ha : Window A) (hb : Window B) (hd : Disjoint A B) (hm : Measurable t)
    (ω : Circle × ℂ) :
    scoreSum (fun a z => Repair.score S (historyWithTies A B t z) a z) A ω ≤
      S (sites ω (B ∪ A)) - S (sites ω B) ∧
    S (sites ω (B ∪ A)) - S (sites ω B) ≤
      scoreSum (fun a z => Repair.score S (history A B t z) a z) A ω := by
  rw [scores_field ht (window_historyWithTies ha hb hm), scores_field ht (window_history ha hb hm),
    sites_union hb.bounded ha.bounded]
  have hdis : Disjoint (sites ω A) (sites ω B) :=
    Finset.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp hd
      ((mem_sites ha.bounded).mp hi) ((mem_sites hb.bounded).mp hj)
  constructor
  · apply hs.le_sweep _ _ (t ∘ position ω) _
    · intro i hi j hj
      rw [Finset.mem_erase, mem_sites (window_historyWithTies ha hb hm _).bounded]
      rcases Finset.mem_union.mp hj with h | h
      · exact ⟨fun e => Finset.disjoint_left.mp hdis hi (e ▸ h), Or.inl ((mem_sites hb.bounded).mp h)⟩
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp h
      exact ⟨hne, Or.inr ⟨(mem_sites ha.bounded).mp hj', h'⟩⟩
    · exact fun _ _ => Finset.notMem_erase _ _
  apply hs.sweep_le hdis (t ∘ position ω)
  intro i _ j hj
  obtain ⟨_,hj'⟩ := Finset.mem_erase.mp hj
  rw [mem_sites (window_history ha hb hm _).bounded] at hj'
  exact Finset.mem_union.mpr (hj'.imp (mem_sites hb.bounded).mpr
    (fun h => Finset.mem_filter.mpr ⟨(mem_sites ha.bounded).mpr h.1,h.2⟩))

theorem bounded_sweep (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : Window B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) :
    average S (B ∪ A) - average S B = ∫ z in A, Repair.pressure S (history A B t z) z := by
  have mp := measurable_score_field S (window_history ha hb hf)
    (measurable_history ha.measurable hb.measurable hf)
  have mq := measurable_score_field S (window_historyWithTies ha hb hf)
    ((measurable_snd hb.measurable).union ((measurable_snd ha.measurable).inter
      (measurableSet_le (hf.comp measurable_snd) (hf.comp measurable_fst))))
  have hp := integrable_scoreSum mp (fun _ _ => Repair.score_bound hm _ _ _) ha
  have hq := integrable_scoreSum mq (fun _ _ => Repair.score_bound hm _ _ _) ha
  have hi := (integrable_sites S (hb.union ha)).sub (integrable_sites S hb)
  have hl := integral_mono hq hi (fun ω => (sweep_sums hs ht ha hb hd hf ω).1)
  have hr := integral_mono hi hp (fun ω => (sweep_sums hs ht ha hb hd hf ω).2)
  rw [integral_scoreSum mq (fun _ _ => Repair.score_bound hm _ _ _) ha] at hl
  rw [integral_scoreSum mp (fun _ _ => Repair.score_bound hm _ _ _) ha] at hr
  unfold average
  rw [← integral_sub (integrable_sites S (hb.union ha)) (integrable_sites S hb)]
  apply le_antisymm hr
  refine le_trans (le_of_eq ?_) hl
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with a h
  apply congrArg (increment S 0)
  ext i
  rw [Repair.mem_env (window_history ha hb hf _), Repair.mem_env (window_historyWithTies ha hb hf _)]
  refine and_congr_right fun hi => or_congr Iff.rfl (and_congr_right fun hx => ?_)
  exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (h i hi hx)⟩

end UniqueCFT.Entropy.Sweep.TwoSided
end
