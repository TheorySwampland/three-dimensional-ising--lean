module

public import UniqueCFT.Entropy.Repair.Baseline
public import UniqueCFT.Entropy.Repair.Bounds
public import UniqueCFT.Geometry.ArcWork
import Mathlib.Tactic.Linarith

/-! Measurability of the actual angular work in the raw lattice radii.
The integration over the infinite ray is performed before the labels
or angles are sampled. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open MeasureTheory Geometry Set Real Filter

/-- Work divided by the opening angle, in absolute lattice radii. -/
def payment (S : Finset Site → ℝ) (s u β : ℝ) :=
  (s * tan (β / 2) * sin β * ray S s u β +
    s ^ 2 * ∫ φ in Ioc 0 β, (1 - cos φ) * fromLeft S s β u β (rise s φ)) / β

variable {Ω : Type*} [MeasurableSpace Ω] {s u β : Ω → ℝ}

private theorem moving_integral {A : Ω → Set ℝ} {F : Ω → ℝ → ℝ}
    (ha : ∀ x, MeasurableSet (A x))
    (hm : MeasurableSet {p : Ω × ℝ | p.2 ∈ A p.1}) (hf : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ y in A x, F x y) := by
  have hi : Measurable (fun p : Ω × ℝ => (A p.1).indicator (F p.1) p.2) :=
    hf.indicator hm
  simp_rw [← integral_indicator (ha _)]
  exact hi.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_rise (hs : Measurable s) (hb : Measurable β) :
    Measurable (fun x => rise (s x) (β x)) :=
  hs.mul (measurable_const.sub (measurable_cos.comp hb))

theorem measurable_ray (S : Finset Site → ℝ) (hs : Measurable s) (hu : Measurable u)
    (hb : Measurable β) : Measurable (fun x => ray S (s x) (u x) (β x)) := by
  unfold ray
  apply Measurable.div _ (measurable_sin.comp hb)
  refine moving_integral (A := fun x => Ioi (rise (s x) (β x)))
    (F := fun x => fromLeft S (s x) (β x) (u x) (β x))
    (fun _ => measurableSet_Ioi) ?_ ?_
  · exact measurableSet_lt ((measurable_rise hs hb).comp measurable_fst) measurable_snd
  exact measurable_fromLeft S (hs.comp measurable_fst) (hb.comp measurable_fst)
    (hu.comp measurable_fst) (hb.comp measurable_fst) measurable_snd

theorem measurable_payment (S : Finset Site → ℝ) (hs : Measurable s) (hu : Measurable u)
    (hb : Measurable β) : Measurable (fun x => payment S (s x) (u x) (β x)) := by
  have hm : Measurable (fun x => ∫ φ in Ioc 0 (β x),
      (1 - cos φ) * fromLeft S (s x) (β x) (u x) (β x) (rise (s x) φ)) := by
    refine moving_integral (A := fun x => Ioc 0 (β x))
      (F := fun x φ => (1 - cos φ) * fromLeft S (s x) (β x) (u x) (β x) (rise (s x) φ))
      (fun _ => measurableSet_Ioc) ?_ ?_
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    exact (measurable_const.sub (measurable_cos.comp measurable_snd)).mul
      (measurable_fromLeft S (hs.comp measurable_fst) (hb.comp measurable_fst)
        (hu.comp measurable_fst) (hb.comp measurable_fst)
        (measurable_rise (hs.comp measurable_fst) measurable_snd))
  have ht : Measurable (fun x => tan (β x / 2)) := by
    simp only [tan_eq_sin_div_cos]
    fun_prop
  exact ((((hs.mul ht).mul (measurable_sin.comp hb)).mul (measurable_ray S hs hu hb)).add
    ((hs.pow_const 2).mul hm)).div hb

variable {S : Finset Site → ℝ} {M N x y b η C : ℝ}

theorem tail_payment (h : StripEntropy S M) (hn : 0 < N) (hx : 0 < x)
    (y : ℝ) (hb : 0 < b) (hp : b < π) :
    (tail h hn hx y hb hp).work / b = payment S (N * x) (N * y) b := by
  simp only [payment, tail, ArcTail.work, intervalIntegral.integral_of_le hb.le]

theorem payment_bound (h : StripEntropy S M) (g : Balance S η) (hx : 0 < x)
    (hy : 0 < y) (hb : b ∈ Ioc 0 η) (hp : b ≤ π / 2) :
    |payment S x y b| ≤ (x + y) * force S x y b := by
  let t := tail h zero_lt_one hx y hb.1 (hb.2.trans_lt g.angle)
  have hf : t.force = force S x y b := by
    simpa only [one_mul] using tail_force h g zero_lt_one hx hy hb
  have hw : t.work / b = payment S x y b := by
    simpa only [one_mul] using tail_payment h zero_lt_one hx y hb.1 (hb.2.trans_lt g.angle)
  have hn : 0 ≤ t.work := (wedge h zero_lt_one hx y hb.1 (hb.2.trans_lt g.angle)).work_nonneg
  rw [← hw, abs_of_nonneg (div_nonneg hn hb.1.le), ← hf]
  exact (t.work_le_force hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy.le)
    t.force_nonneg)

theorem observed_payment {μ : Measure Ω} (h : StripEntropy S M) (g : Balance S η)
    (hf : ForceControl (force S) η C) (hs : Observed μ s) (hu : Observed μ u)
    (hs' : ∀ x, 0 < s x) (hu' : ∀ x, 0 < u x) (hb : b ∈ Ioc 0 η) (hp : b ≤ π / 2) :
    Observed μ (fun x => payment S (s x) (u x) b) := by
  obtain ⟨K,hK⟩ := (hf.observed hs hu (β := fun _ => b) measurable_const hs' hu'
    (Eventually.of_forall fun _ => hb)).bounded
  refine ⟨measurable_payment S hs.measurable hu.measurable measurable_const, K, ?_⟩
  filter_upwards [hK] with x hx
  exact (payment_bound h g (hs' x) (hu' x) hb hp).trans ((le_abs_self _).trans hx)

end UniqueCFT.Entropy.Sweep.Shoulder
end
