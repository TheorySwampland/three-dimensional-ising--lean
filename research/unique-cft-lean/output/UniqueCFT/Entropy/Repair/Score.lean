module

public import UniqueCFT.Entropy.SweepScore
public import UniqueCFT.Entropy.SweepShell

/-! Rooted pressure in a fixed bounded window. The root is always
removed before conditioning, including when the root is already inside
the window. All placements use the same lattice orientation average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Sweep Set MeasureTheory Filter

def environment (A : Set ℂ) (a : Circle) (z : ℂ) : Finset Site :=
  (sites (a, (rotation a).symm z) A).erase 0

def score (S : Finset Site → ℝ) (A : Set ℂ) (a : Circle) (z : ℂ) : ℝ :=
  increment S 0 (environment A a z)

def pressure (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) : ℝ :=
  ∫ a, score S A a z ∂orientation

variable {A B : Set ℂ} {S : Finset Site → ℝ} {M : ℝ}

theorem mem_env (ha : Window A) (a : Circle) (z : ℂ) (i : Site) :
    i ∈ environment A a z ↔ i ≠ 0 ∧ z + rotation a (embed i) ∈ A := by
  rw [environment, Finset.mem_erase, mem_sites ha.bounded]
  simp only [position, map_add, LinearIsometryEquiv.apply_symm_apply, add_comm]

theorem measurable_env (ha : Window A) : Measurable (Function.uncurry (environment A)) := by
  apply measurable_finset_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [Function.uncurry, mem_env ha, hi, ne_eq, not_true_eq_false, false_and]
    exact measurable_const
  have hm : Measurable (fun z : Circle × ℂ => z.2 + rotation z.1 (embed i)) :=
    measurable_snd.add ((Circle.measurable_coe.comp measurable_fst).mul_const _)
  simp only [Function.uncurry, mem_env ha, ne_eq, hi, not_false_eq_true, true_and]
  exact measurableSet_setOfPred.mp (hm ha.measurable)

theorem measurable_score (S : Finset Site → ℝ) (ha : Window A) :
    Measurable (Function.uncurry (score S A)) :=
  (measurable_of_countable (increment S 0)).comp (measurable_env ha)

theorem measurable_pressure (S : Finset Site → ℝ) (ha : Window A) :
    Measurable (pressure S A) :=
  (measurable_score S ha).stronglyMeasurable.integral_prod_left.measurable

theorem score_bound (hm : SiteBound S M) (A : Set ℂ) (a : Circle) (z : ℂ) :
    |score S A a z| ≤ M := hm _ _

theorem pressure_bound (hm : SiteBound S M) (A : Set ℂ) (z : ℂ) : |pressure S A z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => score S A a z) (integrable_const M)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact score_bound hm _ _ _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem pressure_integrable (hm : SiteBound S M) (ha : Window A) (hb : Window B) :
    IntegrableOn (pressure S A) B := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hb.bounded.measure_lt_top.ne
  exact Integrable.of_bound (measurable_pressure S ha).aestronglyMeasurable M
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact pressure_bound hm _ _)

theorem shift_env (ha : Window A) (ω : Circle × ℂ) (i : Site) :
    (environment A ω.1 (position ω i)).image (fun j => j + i) = (sites ω A).erase i := by
  ext j
  have he : (∃ k ∈ environment A ω.1 (position ω i), k + i = j) ↔
      j - i ∈ environment A ω.1 (position ω i) := by
    constructor
    · rintro ⟨_, h, rfl⟩
      simpa using h
    exact fun h => ⟨_, h, sub_add_cancel j i⟩
  rw [Finset.mem_image, he, mem_env ha, sub_ne_zero, add_comm, ← position_add, sub_add_cancel,
    Finset.mem_erase, mem_sites ha.bounded]

theorem sum_eq (hs : TranslationInvariant S) (ha : Window A) (B : Set ℂ) (ω : Circle × ℂ) :
    scoreSum (score S A) B ω =
      ∑ i ∈ sites ω B, increment S i ((sites ω A).erase i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← shift_env ha]
  simpa only [score, zero_add] using
    (hs.increment_add i 0 (environment A ω.1 (position ω i))).symm

end UniqueCFT.Entropy.Repair
end
