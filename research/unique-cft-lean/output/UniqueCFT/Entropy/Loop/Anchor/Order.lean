module

public import UniqueCFT.Entropy.Loop.Anchor.Average
public import UniqueCFT.Entropy.Loop.ForceFinite
public import UniqueCFT.Entropy.SweepOrder
public import Mathlib.Order.Prod.Lex.Basic

/-! An ordering of a planar sweep with a deterministic rule for
simultaneous entries. Reversing the whole order complements the
predecessor sets on every sampled lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open MeasureTheory Set

structure Order (ι : Type*) [LinearOrder ι] where
  rank : ℂ → ι
  inj : Function.Injective rank
  before : MeasurableSet {p : ℂ × ℂ | rank p.2 < rank p.1}

abbrev Index := Lex (ℝ × Lex (ℝ × ℝ))

def key (f : ℂ → ℝ) (z : ℂ) : Index := toLex (f z,toLex (z.re,z.im))

theorem key_lt {f : ℂ → ℝ} {z w : ℂ} :
    key f z < key f w ↔ f z < f w ∨ (f z = f w ∧ (z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im))) := by
  simp only [key,Prod.Lex.toLex_lt_toLex]

def byTime (f : ℂ → ℝ) (hf : Measurable f) : Order Index where
  rank := key f
  inj := by
    intro z w he
    have hh := toLex.injective (congrArg Prod.snd (toLex.injective he))
    exact Complex.ext (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  before := by
    simp only [key_lt,ofPred_or,ofPred_and]
    exact (measurableSet_lt (hf.comp measurable_snd) (hf.comp measurable_fst)).union
      ((measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)).inter
        ((measurableSet_lt (Complex.measurable_re.comp measurable_snd)
          (Complex.measurable_re.comp measurable_fst)).union
        ((measurableSet_eq_fun (Complex.measurable_re.comp measurable_snd)
          (Complex.measurable_re.comp measurable_fst)).inter
        (measurableSet_lt (Complex.measurable_im.comp measurable_snd)
          (Complex.measurable_im.comp measurable_fst)))))

namespace Order
variable {ι : Type*} [LinearOrder ι] (o : Order ι)
    {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ}

def reverse : Order (OrderDual ι) where
  rank z := OrderDual.toDual (o.rank z)
  inj := OrderDual.toDual.injective.comp o.inj
  before := measurable_swap o.before

def history (A B : Set ℂ) (z : ℂ) := B ∪ {w ∈ A | o.rank w < o.rank z}

theorem measurable_history (ha : Window A) (hb : Window B) :
    MeasurableSet {p : ℂ × ℂ | p.2 ∈ o.history A B p.1} :=
  (measurable_snd hb.measurable).union ((measurable_snd ha.measurable).inter o.before)

theorem window (ha : Window A) (hb : Window B) (z : ℂ) : Window (o.history A B z) :=
  ⟨(measurable_const.prodMk measurable_id) (o.measurable_history ha hb),
    (hb.union ha).bounded.subset (union_subset_union Subset.rfl (fun _ h => h.1))⟩

def read (S : Finset Site → ℝ) (A B : Set ℂ) (a : Circle) (z : ℂ) :=
  TwoSided.score S (TwoSided.condition (o.history A B z) z a)

theorem measurable_read (S : Finset Site → ℝ) (ha : Window A) (hb : Window B) :
    Measurable (Function.uncurry (o.read S A B)) := by
  apply TwoSided.measurable_score
  intro i
  have hm : Measurable (fun p : Circle × ℂ => (p.2,p.2 + rotation p.1 (embed i))) := by
    simp only [rotation_apply]
    exact measurable_snd.prodMk (measurable_snd.add
      ((Circle.measurable_coe.comp measurable_fst).mul_const _))
  exact hm (o.measurable_history ha hb)

theorem index_inj (ω : Circle × ℂ) : Function.Injective (o.rank ∘ position ω) := by
  intro i j he
  exact embed_injective (add_right_cancel ((rotation ω.1).injective (o.inj he)))

theorem sites_history (ha : Window A) (hb : Window B) (hd : Disjoint A B)
    (ω : Circle × ℂ) (i : Site) (hi : i ∈ sites ω A) :
    (sites ω (o.history A B (position ω i))).erase i =
      sites ω B ∪ earlier (o.rank ∘ position ω) (sites ω A) i := by
  ext j
  rw [Finset.mem_erase,mem_sites (o.window ha hb _).bounded,Finset.mem_union,
    mem_sites hb.bounded,earlier,Finset.mem_filter,mem_sites ha.bounded]
  refine and_iff_right_of_imp ?_
  rintro (h|h) rfl
  · exact disjoint_left.mp hd ((mem_sites ha.bounded).mp hi) h
  exact lt_irrefl _ h.2

theorem added (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ha : Window A) (hb : Window B) (hd : Disjoint A B)
    (ω : Circle × ℂ) :
    scoreSum (o.read S A B) A ω = S (sites ω (A ∪ B)) - S (sites ω B) := by
  rw [sites_union ha.bounded hb.bounded, Finset.union_comm,
    sweep_eq _ _ (o.index_inj ω).injOn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [read,TwoSided.finite_score hs hm he (o.window ha hb _),
    ← o.sites_history ha hb hd ω i hi,← Repair.shift_env (o.window ha hb _)]
  simpa only [Repair.score,zero_add] using
    (ht.increment_add i 0 (Repair.environment (o.history A B (position ω i))
      ω.1 (position ω i))).symm

theorem integral (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ha : Window A) (hb : Window B) (hd : Disjoint A B) :
    (∫ z in A, TwoSided.pressure S (o.history A B z) z) =
      average S (A ∪ B) - average S B := by
  unfold average
  rw [← integral_sub (integrable_sites S (ha.union hb)) (integrable_sites S hb)]
  exact (integral_scoreSum (o.measurable_read S ha hb)
    (fun _ _ => TwoSided.score_bound hm _) ha).symm.trans
    (integral_congr_ae (.of_forall (o.added hs ht hm he ha hb hd)))

end Order
end UniqueCFT.Entropy.Sweep.Anchor
end
