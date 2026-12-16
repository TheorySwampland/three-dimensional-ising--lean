module

public import UniqueCFT.Entropy.Inner.Radial
public import UniqueCFT.Entropy.Inner.Change

/-! Measurable cap masks and the per-site cost of discarding a small
horizontal component of the normal. The zero-measure ties are removed
before varying the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open scoped Classical

/-- A mask may vary with radius. Its loss is measured after multiplication
by the Jacobian of the change to the radial sweep. -/
structure Mask (m : ℝ → ℂ → ℝ) (ε : ℝ) : Prop where
  measurable : Measurable (Function.uncurry m)
  nonneg : ∀ r z, 0 ≤ m r z
  le_one : ∀ r z, m r z ≤ 1
  error : ∀ r : ℝ, 0 < r → ∀ z : ℂ, |z.im| < r →
    chord r z.im / r * (1 - m r z) ≤ ε

variable {S : Finset Site → ℝ} {P : Set ℂ} {m : ℝ → ℂ → ℝ} {b ε r v a R : ℝ}

theorem Mask.at_radius (hm : Mask m ε) (r : ℝ) : Measurable (m r) :=
  hm.measurable.comp (measurable_const.prodMk measurable_id)

/-- Charge the discarded part to a single actual root. Radial ties
are omitted here and recovered after averaging over the orientation. -/
def entryLoss (S : Finset Site → ℝ) (P : Set ℂ) (m : ℝ → ℂ → ℝ) (a : ℝ)
    (r : ℝ) (ω : Circle × ℂ) (i : Site) :=
  if i ∈ sites ω (wing r 0 (a*r)) ∧ Solo ω (arrival r ω i) i then
    (1 - m r (position ω i)) * siteGain S (sites ω P) (capHistory r ω i) i
  else 0

section Measurable

variable {α : Type*} [MeasurableSpace α] {ω : α → Circle × ℂ} {s t : α → ℝ}

theorem measurable_arrival (hω : Measurable ω) (hr : Measurable t) (i : Site) :
    Measurable (fun x => arrival (t x) (ω x) i) := by
  have hp := (measurable_position i).comp hω
  exact (Complex.measurable_re.comp hp).sub
    (Real.continuous_sqrt.measurable.comp ((hr.pow_const 2).sub
      ((Complex.measurable_im.comp hp).pow_const 2)))

theorem measurable_radialClock (hω : Measurable ω) (hs : Measurable s) (i : Site) :
    Measurable (fun x => radialClock (ω x) (s x) i) :=
  measurable_radialTime.comp (hs.prodMk ((measurable_position i).comp hω))

theorem measurableSet_solo (hω : Measurable ω) (hs : Measurable s) (i : Site) :
    MeasurableSet {x | Solo (ω x) (s x) i} := by
  simp only [Solo, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_radialClock hω hs j)
      (measurable_radialClock hω hs i)).compl

theorem measurable_radialGain (S : Finset Site → ℝ) (hP : Window P)
    (hω : Measurable ω) (R : ℝ) (hs : Measurable s) (i : Site) :
    Measurable (fun x => radialGain S P (ω x) R (s x) i) := by
  have ht := measurable_radialClock hω hs i
  exact Measurable.ite ((measurableSet_lt ht measurable_const).inter (measurableSet_solo hω hs i))
    (measurable_siteGain S ((measurable_sites hP).comp hω)
      (measurable_tube_sites hω ht measurable_const hs) i) measurable_const

theorem measurable_entryLoss (S : Finset Site → ℝ) (hP : Window P) (hm : Mask m ε)
    (a : ℝ) (ht : Measurable t) (hω : Measurable ω) (i : Site) :
    Measurable (fun x => entryLoss S P m a (t x) (ω x) i) := by
  have hs := measurable_wing_sites hω ht (measurable_const (a := (0 : ℝ))) (ht.const_mul a)
  have he : MeasurableSet {x | i ∈ sites (ω x) (wing (t x) 0 (a * t x))} :=
    measurableSet_setOfPred.mpr (measurable_finset_iff.mp hs i)
  exact Measurable.ite (he.inter (measurableSet_solo hω (measurable_arrival hω ht i) i))
    ((measurable_const.sub (hm.measurable.comp
      (ht.prodMk ((measurable_position i).comp hω)))).mul
      (measurable_siteGain S ((measurable_sites hP).comp hω)
        (measurable_capHistory hω ht i) i)) measurable_const

end Measurable

theorem entryLoss_abs (hb : SiteBound S b) (hm : Mask m ε) (P : Set ℂ)
    (a r : ℝ) (ω : Circle × ℂ) (i : Site) :
    |entryLoss S P m a r ω i| ≤ 2*b := by
  unfold entryLoss
  split
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm.le_one _ _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hm.nonneg _ _))).trans
      (siteGain_abs hb _ _ _)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb i ∅))

theorem entryLoss_support {ω : Circle × ℂ} {i : Site} (hr : r ≤ R) (ha : 0 ≤ a)
    (hf : entryLoss S P m a r ω i ≠ 0) :
    |(position ω i).im| < r ∧ arrival r ω i ∈ Icc 0 (a*R) := by
  unfold entryLoss at hf
  split at hf
  · next h =>
    obtain ⟨hy, h₀, h₁⟩ := entry_time h.1
    exact ⟨hy, h₀, h₁.le.trans (mul_le_mul_of_nonneg_left hr ha)⟩
  · exact (hf rfl).elim

/-- The two histories agree exactly at a cap entry. -/
theorem entryLoss_le_radial (h : Submodular S) (hP : Window P)
    (hd : Disjoint (tube R 0 (a*R)) P) (ha : 0 ≤ a) (hm : Mask m ε)
    {ω : Circle × ℂ} {i : Site} (hr : r < R) (hf : entryLoss S P m a r ω i ≠ 0) :
    chord r (position ω i).im / r * entryLoss S P m a r ω i ≤
      ε * radialGain S P ω R (arrival r ω i) i := by
  obtain ⟨hy, hs, hu⟩ := entryLoss_support hr.le ha hf
  have he : radialClock ω (arrival r ω i) i = r := cap_time_radial hy hs
  unfold entryLoss at hf ⊢
  split
  · next hi =>
    have hn := radialGain_nonneg h hP (hd.mono_left (tube_mono le_rfl hu _)) hs ω i
    have hh : radialGain S P ω R (arrival r ω i) i =
        siteGain S (sites ω P) (capHistory r ω i) i := by
      rw [radialGain, ite_eq_left (And.intro (he.trans_lt hr) hi.2), he]
      rfl
    rw [hh] at hn ⊢
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm.error _ ((abs_nonneg _).trans_lt hy) _ hy) hn
  · next hi => exact (hf (ite_eq_right hi)).elim

end UniqueCFT.Entropy.Sweep.Inner
end
