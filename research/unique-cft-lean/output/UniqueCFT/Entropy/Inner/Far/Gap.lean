module

public import UniqueCFT.Entropy.Inner.Far.Pass
public import UniqueCFT.Entropy.Inner.Far.Arm
public import UniqueCFT.Entropy.Inner.Far.Motion
import Mathlib.Tactic.Linarith

/-! The discrepancy between a finite pair of wings and the original
unbounded shoulder, integrated over a single sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Polygon

def pair (β b r : ℝ) := back (8*reach b) (tilt b) r ∪
  outgoing (8*reach b) (tilt b) (3*β/8) (skew β) r

theorem window_pair (β b r : ℝ) : Window (pair β b r) :=
  (window_back _ _ _).union (window_outgoing _ _ _ _ _)

def columnPrice (S : Finset Site → ℝ) (β b r θ : ℝ) :=
  max 0 (rootCost S (pair β b r) (capPoint r 0 θ) -
    TwoSided.pressure S (Shoulder.left r (β/2)) (-Shoulder.point r (β/2) (Shoulder.rise r θ)))

def columnGap (S : Finset Site → ℝ) (β b r : ℝ) :=
  ∫ θ in sectionArc β b, columnPrice S β b r θ

variable {S : Finset Site → ℝ} {M : ℝ}

theorem columnPrice_nonneg (S : Finset Site → ℝ) (β b r θ : ℝ) :
    0 ≤ columnPrice S β b r θ := le_max_left _ _

theorem columnPrice_bound (h : SiteBound S M) (β b r θ : ℝ) :
    |columnPrice S β b r θ| ≤ 2*M := by
  rw [abs_of_nonneg (columnPrice_nonneg _ _ _ _ _)]
  have h₁ := rootCost_bound h (pair β b r) (capPoint r 0 θ)
  have h₂ := TwoSided.pressure_bound h (Shoulder.left r (β/2))
    (-Shoulder.point r (β/2) (Shoulder.rise r θ))
  exact max_le (by linarith only [(abs_nonneg _).trans h₁])
    (by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1])

theorem measurable_columnPrice (S : Finset Site → ℝ) (β b : ℝ) :
    Measurable (Function.uncurry (columnPrice S β b)) := by
  have hp : MeasurableSet {p : ℝ × ℂ | p.2 ∈ pair β b p.1} :=
    (back_graph _ _).union (outgoing_graph _ _ _ _)
  have hf : Measurable (fun x : ℝ × ℝ => Shoulder.rise x.1 x.2) :=
    measurable_fst.mul (measurable_const.sub (Real.measurable_cos.comp measurable_snd))
  exact measurable_const.max ((measurable_rootCost S (K := fun x : ℝ × ℝ => pair β b x.1)
    ((measurable_fst.fst.prodMk measurable_snd) hp)
    (measurable_capPoint measurable_fst measurable_const measurable_snd)).sub
      (TwoSided.measurable_pressure S (Shoulder.measurable_left measurable_fst measurable_const)
        (Shoulder.measurable_point measurable_fst measurable_const hf).neg))

theorem measurable_columnGap (S : Finset Site → ℝ) (β b : ℝ) :
    Measurable (columnGap S β b) :=
  (measurable_columnPrice S β b).stronglyMeasurable.integral_prod_right.measurable

theorem integrable_columnPrice (h : SiteBound S M) (β b r : ℝ) :
    IntegrableOn (columnPrice S β b r) (sectionArc β b) := by
  have : IsFiniteMeasure (volume.restrict (sectionArc β b)) := by unfold sectionArc; infer_instance
  exact Integrable.of_bound ((measurable_columnPrice S β b).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2*M)
      (.of_forall fun θ => by rw [Real.norm_eq_abs]; exact columnPrice_bound h β b r θ)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
