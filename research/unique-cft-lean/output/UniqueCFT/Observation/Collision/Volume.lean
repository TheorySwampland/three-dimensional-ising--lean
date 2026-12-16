module

public import UniqueCFT.Observation.Collision.Localization
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volumes of the removed coordinates

The middle point of a triple is integrated last. The two remaining
fibers are independent balls centered at that point. Only an upper
bound on the volume of a ball is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory Metric

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ]

private theorem fiber_volume {ν : Measure Y} [IsFiniteMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {M : ℝ}
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ M) :
    (μ.prod ν).real S ≤ μ.real Set.univ * M := by
  have hi : Integrable (S.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const _).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  calc
    _ ≤ ∫ _ : X, M ∂μ := by
      apply integral_mono hi.integral_prod_left (integrable_const _)
      intro x
      have he : (fun y => S.indicator (1 : X × Y → ℝ) (x, y)) =
          (Prod.mk x ⁻¹' S).indicator (1 : Y → ℝ) := rfl
      dsimp only
      rw [he, integral_indicator_one (measurable_prodMk_left hs)]
      exact h x
    _ = _ := by rw [integral_const, smul_eq_mul]

variable [PseudoMetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    {Q : ℝ} {s : Regime} {N : ℕ}

/-- Upper volume growth in the outer domain and in smaller metric balls. -/
structure VolumeBound (s : Regime) (μ : Measure X) (Q : ℝ) : Prop where
  one_le : 1 ≤ Q
  total : μ.real Set.univ ≤ (Q * s.l ^ (3 / 2 : ℝ)) ^ 2
  ball : ∀ x r, 0 < r → μ.real (closedBall x r) ≤ (Q * r ^ (3 / 2 : ℝ)) ^ 2

/-- Configuration set for two removed positions. -/
def pairRegion (r : ℝ) : Set (Fin 2 → X) := {y | dist (y 0) (y 1) ≤ r}

/-- Configuration set for three removed positions. -/
def tripleRegion (r t : ℝ) : Set (Fin 3 → X) :=
  {y | dist (y 0) (y 1) ≤ r ∧ dist (y 1) (y 2) ≤ t}

theorem measurable_pairRegion (r : ℝ) : MeasurableSet (pairRegion (X := X) r) :=
  measurableSet_le (by fun_prop) measurable_const

theorem measurable_tripleRegion (r t : ℝ) : MeasurableSet (tripleRegion (X := X) r t) := by
  rw [tripleRegion, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
    (measurableSet_le (by fun_prop) measurable_const)

namespace VolumeBound

omit [BorelSpace X] in
theorem single (h : VolumeBound s μ Q) :
    (locations μ 1).real Set.univ ≤ (Q ^ 3 * s.l ^ (3 / 2 : ℝ)) ^ 2 := by
  have he : (locations μ 1).real Set.univ = μ.real Set.univ := by
    simp [locations, Measure.real, Measure.pi_univ]
  rw [he]
  refine h.total.trans ?_
  have hQ := h.one_le
  have hl := s.pos
  gcongr
  exact le_self_pow₀ hQ (by norm_num)

theorem pair (h : VolumeBound s μ Q) {r : ℝ} (hr : 0 < r) :
    (locations μ 2).real (pairRegion r) ≤
      (Q ^ 3 * (s.l ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ))) ^ 2 := by
  let S : Set (X × X) := {z | dist z.1 z.2 ≤ r}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he : (locations μ 2).real (pairRegion r) = (μ.prod μ).real S := by
    unfold Measure.real
    rw [← (measurePreserving_finTwoArrow μ).map_eq, Measure.map_apply
      (measurePreserving_finTwoArrow μ).measurable hs]
    rfl
  have hf (x : X) : μ.real (Prod.mk x ⁻¹' S) ≤ (Q * r ^ (3 / 2 : ℝ)) ^ 2 := by
    have hx : Prod.mk x ⁻¹' S = closedBall x r := by
      ext y
      simp [S, dist_comm x y]
    rw [hx]
    exact h.ball x r hr
  rw [he]
  refine (fiber_volume hs hf).trans ((mul_le_mul_of_nonneg_right h.total
    (sq_nonneg _)).trans ?_)
  rw [← mul_pow, show Q * s.l ^ (3 / 2 : ℝ) * (Q * r ^ (3 / 2 : ℝ)) =
    Q ^ 2 * (s.l ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) by ring]
  have hQ := h.one_le
  have hl := s.pos
  gcongr; norm_num

theorem triple (h : VolumeBound s μ Q) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (locations μ 3).real (tripleRegion r t) ≤
      (Q ^ 3 * (s.l ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ))) ^ 2 := by
  let S : Set (X × X × X) := {z | dist z.2.1 z.1 ≤ r ∧ dist z.1 z.2.2 ≤ t}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_and]
    exact MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
      (measurableSet_le (by fun_prop) measurable_const)
  have he : (locations μ 3).real (tripleRegion r t) = (μ.prod (μ.prod μ)).real S := by
    have ha := measurePreserving_piFinSuccAbove (n := 2) (fun _ => μ) 1
    have hb := ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp ha
    unfold Measure.real
    rw [← hb.map_eq, Measure.map_apply hb.measurable hs]
    rfl
  have hf (x : X) : (μ.prod μ).real (Prod.mk x ⁻¹' S) ≤
      (Q * r ^ (3 / 2 : ℝ)) ^ 2 * (Q * t ^ (3 / 2 : ℝ)) ^ 2 := by
    have hx : Prod.mk x ⁻¹' S = closedBall x r ×ˢ closedBall x t := by
      ext y
      simp [S, dist_comm x y.2]
    rw [hx, measureReal_prod_prod]
    exact mul_le_mul (h.ball x r hr) (h.ball x t ht) measureReal_nonneg (sq_nonneg _)
  rw [he]
  refine (fiber_volume hs hf).trans ((mul_le_mul_of_nonneg_right h.total
    (by positivity)).trans_eq ?_)
  ring

end VolumeBound
end UniqueCFT.Observation.Collision
end
