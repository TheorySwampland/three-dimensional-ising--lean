module

public import UniqueCFT.Entropy.Inner.Polygon.Root
public import UniqueCFT.Entropy.Inner.Root
import Mathlib.Tactic.Linarith

/-! A measurable family of conditioning windows indexed by the
physical position of the root. A marked observation may count a
previously occupied site at its erased increment or at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Filter Polygon
open scoped Classical

structure Moving (A : ℂ → Set ℂ) : Prop where
  window : ∀ z, Window (A z)
  graph : MeasurableSet {p : ℂ × ℂ | p.2 ∈ A p.1}

variable {A C : ℂ → Set ℂ} {S : Finset Site → ℝ} {M : ℝ} {T : Set ℂ}

theorem Moving.const (hT : Window T) : Moving (fun _ => T) :=
  ⟨fun _ => hT,measurable_snd hT.measurable⟩

theorem Moving.compose {B : ℝ → Set ℂ} {f : ℂ → ℝ}
    (hB : ∀ r, Window (B r)) (hg : MeasurableSet {p : ℝ × ℂ | p.2 ∈ B p.1})
    (hf : Measurable f) : Moving (fun z => B (f z)) :=
  ⟨fun _ => hB _, ((hf.comp measurable_fst).prodMk measurable_snd) hg⟩

theorem Moving.union (h : Moving A) (k : Moving C) : Moving (fun z => A z ∪ C z) :=
  ⟨fun _ => (h.window _).union (k.window _),h.graph.union k.graph⟩

theorem Moving.inter (h : Moving A) (k : Moving C) : Moving (fun z => A z ∩ C z) :=
  ⟨fun _ => (h.window _).inter (k.window _),h.graph.inter k.graph⟩

theorem Moving.diff (h : Moving A) (k : Moving C) : Moving (fun z => A z \ C z) :=
  ⟨fun _ => (h.window _).sdiff (k.window _),h.graph.diff k.graph⟩

def sampled (S : Finset Site → ℝ) (A : ℂ → Set ℂ) (erase : Bool) (ω : Circle × ℂ) (i : Site) :=
  let W := sites ω (A (position ω i))
  increment S i (if erase then W.erase i else W)

def price (S : Finset Site → ℝ) (A : ℂ → Set ℂ) (erase : Bool) (z : ℂ) :=
  if erase = true ∨ z ∉ A z then rootCost S (A z) z else 0

def test (S : Finset Site → ℝ) (A : ℂ → Set ℂ) (erase : Bool) (a : Circle) (z : ℂ) :=
  if erase = true ∨ z ∉ A z then Repair.score S (A z) a z else 0

theorem Moving.test_measurable (h : Moving A) (S : Finset Site → ℝ) (e : Bool) :
    Measurable (Function.uncurry (test S A e)) := by
  have hg : MeasurableSet {p : Circle × ℂ | e = true ∨ p.2 ∉ A p.2} :=
    (MeasurableSet.const _).union (((measurable_snd.prodMk measurable_snd) h.graph).compl)
  have hm : Measurable (fun p : Circle × ℂ => Repair.environment (A p.2) p.1 p.2) := by
    apply measurable_finset_iff.mpr
    intro i
    have hu : Measurable (fun p : Circle × ℂ => (p.2,p.2 + rotation p.1 (embed i))) :=
      measurable_snd.prodMk (measurable_snd.add ((Circle.measurable_coe.comp measurable_fst).mul_const _))
    simp only [Repair.mem_env (h.window _)]
    exact measurableSet_setOfPred.mp ((MeasurableSet.const _).inter (hu h.graph))
  exact Measurable.ite hg ((measurable_of_countable (increment S 0)).comp hm) measurable_const

theorem test_bound (hm : SiteBound S M) (A : ℂ → Set ℂ) (e : Bool) (a : Circle) (z : ℂ) :
    |test S A e a z| ≤ M := by
  unfold test
  split
  · exact Repair.score_bound hm _ _ _
  rw [abs_zero]
  exact (abs_nonneg _).trans (hm 0 ∅)

theorem price_bound (hm : SiteBound S M) (A : ℂ → Set ℂ) (e : Bool) (z : ℂ) :
    |price S A e z| ≤ M := by
  unfold price
  split
  · exact rootCost_bound hm _ _
  rw [abs_zero]
  exact (abs_nonneg _).trans (hm 0 ∅)

theorem Moving.price_measurable (h : Moving A) (S : Finset Site → ℝ) (e : Bool) :
    Measurable (price S A e) := by
  have hg : MeasurableSet {z : ℂ | e = true ∨ z ∉ A z} :=
    (MeasurableSet.const _).union (((measurable_id.prodMk measurable_id) h.graph).compl)
  exact Measurable.ite hg (measurable_rootCost S h.graph measurable_id) measurable_const

theorem Moving.sampled_eq (h : Moving A) (ht : TranslationInvariant S)
    (e : Bool) (ω : Circle × ℂ) (i : Site) :
    sampled S A e ω i = test S A e ω.1 (position ω i) := by
  let W := A (position ω i)
  have he : increment S i ((sites ω W).erase i) = Repair.score S W ω.1 (position ω i) := by
    rw [← Repair.shift_env (h.window _) ω i]
    simpa only [Repair.score,zero_add] using ht.increment_add i 0
      (Repair.environment W ω.1 (position ω i))
  unfold sampled test
  cases e
  · simp only [Bool.false_eq_true, false_or, ite_false]
    by_cases hi : position ω i ∈ W
    · have hw := (mem_sites (h.window _).bounded).mpr hi
      rw [ite_eq_right (not_not.mpr hi),
        increment,Finset.insert_eq_of_mem hw,sub_self]
    · rw [ite_eq_left hi,← he,Finset.erase_eq_of_notMem
        (mt (mem_sites (h.window _).bounded).mp hi)]
  · simpa only [true_or,ite_true] using he

theorem Moving.integral (h : Moving A) (hs : StripEntropy S M) (hT : Window T) (e : Bool) :
    Integrable (fun ω => ∑ i ∈ sites ω T, sampled S A e ω i) law ∧
    IntegrableOn (price S A e) T ∧
      (∫ ω, ∑ i ∈ sites ω T, sampled S A e ω i ∂law) = ∫ z in T, price S A e z := by
  have hi := h.test_measurable S e
  have hb := test_bound hs.site A e
  simp_rw [h.sampled_eq hs.translate]
  refine ⟨integrable_scoreSum hi hb hT,?_,(integral_scoreSum hi hb hT).trans ?_⟩
  · have : IsFiniteMeasure (volume.restrict T) :=
      isFiniteMeasure_restrict.mpr hT.bounded.measure_lt_top.ne
    exact Integrable.of_bound (h.price_measurable S e).aestronglyMeasurable M
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact price_bound hs.site A e z)
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold price test
  by_cases hz : e = true ∨ z ∉ A z
  · simp only [ite_eq_left hz]
    exact (rootCost_eq_pressure hs.submod hs.site (h.window z) z).symm
  simp only [ite_eq_right hz,integral_zero]

def delta (S : Finset Site → ℝ) (P : Set ℂ) (z : ℂ) :=
  if z ∈ P then 0 else rootCost S P z

def fourPrice (S : Finset Site → ℝ) (P R : Set ℂ) (z : ℂ) :=
  delta S P z + delta S R z - delta S (P ∩ R) z - delta S (P ∪ R) z

theorem price_false (S : Finset Site → ℝ) (A : ℂ → Set ℂ) (z : ℂ) :
    price S A false z = delta S (A z) z := by
  by_cases hz : z ∈ A z <;> simp [price,delta,hz]

theorem price_true (S : Finset Site → ℝ) (A : ℂ → Set ℂ) (z : ℂ) :
    price S A true z = rootCost S (A z) z := by simp [price]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
