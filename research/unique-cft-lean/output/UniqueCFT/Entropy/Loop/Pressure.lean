module

public import UniqueCFT.Entropy.Loop.Clock
public import UniqueCFT.Entropy.SweepContinuity

/-! Rooted pressure of the rotating arc. The strict and weak entry
clocks bound every possible finite ordering. They give the same
orientation average because other sites almost surely miss the cap
circle at the root's entry time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric MeasureTheory Filter

/-- A fixed angular threshold, with or without simultaneous arrivals. -/
def past (d r θ : ℝ) (ties : Bool) : Set ℂ :=
  {w | ‖w‖ ∈ radial d r ∧ -aperture d r ‖w‖ < w.arg ∧
    if ties then clock d r w ≤ θ else clock d r w < θ}

theorem past_bounded (d r θ : ℝ) (ties : Bool) : Bornology.IsBounded (past d r θ ties) :=
  (isBounded_ball (x := (0 : ℂ)) (r := d + r)).subset fun z hz => by
    rw [mem_ball, dist_zero_right]
    exact hz.1.2

/-- The lattice is moved so the root lies at z, and the root is erased
from the conditioning set even when simultaneous arrivals are included. -/
def observed (d r : ℝ) (ties : Bool) (a : Circle) (z : ℂ) : Finset Site :=
  (sites (a, (rotation a).symm z) (past d r (clock d r z) ties)).erase 0

theorem mem_observed (d r : ℝ) (ties : Bool) (a : Circle) (z : ℂ) (i : Site) :
    i ∈ observed d r ties a z ↔ i ≠ 0 ∧ z + rotation a (embed i) ∈ past d r (clock d r z) ties := by
  rw [observed, Finset.mem_erase, mem_sites (past_bounded _ _ _ _)]
  simp only [position, map_add, LinearIsometryEquiv.apply_symm_apply, add_comm]

theorem measurable_observed (d r : ℝ) (ties : Bool) :
    Measurable (Function.uncurry (observed d r ties)) := by
  apply measurable_finset_iff.mpr
  intro i
  have hm : Measurable (fun z : Circle × ℂ => z.2 + rotation z.1 (embed i)) :=
    measurable_snd.add ((Circle.measurable_coe.comp measurable_fst).mul_const _)
  have hr := (measurable_aperture d r).comp hm.norm
  have hc := (measurable_clock d r).comp hm
  have hp : Measurable (fun z : Circle × ℂ => clock d r z.2) :=
    (measurable_clock d r).comp measurable_snd
  by_cases hi : i = 0
  · simp only [Function.uncurry, mem_observed, hi, ne_eq, not_true_eq_false, false_and]
    exact measurable_const
  simp only [Function.uncurry, mem_observed, past, mem_ofPred_eq, ne_eq, hi, not_false_eq_true, true_and, radial]
  apply measurableSet_setOfPred.mp
  simp only [ofPred_and]
  apply MeasurableSet.inter (hm.norm (measurableSet_Ioo (a := d - r) (b := d + r)))
  apply MeasurableSet.inter (measurableSet_lt hr.neg (Complex.measurable_arg.comp hm))
  cases ties
  · exact measurableSet_lt hc hp
  · exact measurableSet_le hc hp

def score (S : Finset Site → ℝ) (d r : ℝ) (ties : Bool) (a : Circle) (z : ℂ) : ℝ :=
  increment S 0 (observed d r ties a z)

def pressure (S : Finset Site → ℝ) (d r : ℝ) (z : ℂ) : ℝ :=
  ∫ a, score S d r false a z ∂orientation

variable {S : Finset Site → ℝ} {d r M : ℝ} {z : ℂ}

theorem measurable_score (S : Finset Site → ℝ) (d r : ℝ) (ties : Bool) :
    Measurable (Function.uncurry (score S d r ties)) :=
  (measurable_of_countable (increment S 0)).comp (measurable_observed _ _ _)

theorem measurable_pressure (S : Finset Site → ℝ) (d r : ℝ) :
    Measurable (pressure S d r) :=
  (measurable_score S d r false).stronglyMeasurable.integral_prod_left.measurable

theorem score_bound (hb : SiteBound S M) (d r : ℝ) (ties : Bool) (a : Circle) (z : ℂ) :
    |score S d r ties a z| ≤ M := hb _ _

theorem pressure_bound (hb : SiteBound S M) (d r : ℝ) (z : ℂ) :
    |pressure S d r z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => score S d r false a z) (integrable_const M)
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact score_bound hb _ _ _ _ _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem Gap.score_eq (h : Gap d r) (hz : ‖z‖ ∈ radial d r) (S : Finset Site → ℝ) :
    ∀ᵐ a ∂orientation, score S d r true a z = score S d r false a z := by
  filter_upwards [ae_no_ties_at h.pos (h.entry_dist hz)] with a ha
  apply congrArg (increment S 0)
  ext i
  rw [mem_observed, mem_observed]
  let w := z + rotation a (embed i)
  constructor
  · rintro ⟨hi, hw, hu, he⟩
    change clock d r w ≤ clock d r z at he
    refine ⟨hi, hw, hu, he.lt_of_ne ?_⟩
    intro ht
    apply ha i hi
    rw [← ht]
    exact h.entry_dist hw
  · rintro ⟨hi, hw, hu, he⟩
    exact ⟨hi, hw, hu, le_of_lt he⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
