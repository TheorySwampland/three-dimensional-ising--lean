module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuous covering by translated balls. Each close pair belongs to
a family of common windows whose centers have measure bounded below by
the volume of a small ball. No choice of a lattice partition is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Filter Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Y} [SFinite μ] {f : Y → ℝ} {D : ℝ}

/-- An integral form of double counting incidences. -/
theorem integral_cover {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set Y} {A : Set (Y × X)} {q : ℝ}
    (hf : Integrable f μ) (hn : ∀ y, 0 ≤ f y)
    (hs : MeasurableSet S) (hA : MeasurableSet A)
    (hq : ∀ᵐ y ∂μ, y ∈ S → q ≤ ν.real (Prod.mk y ⁻¹' A))
    (hD : ∀ x, (∫ y in (fun y => (y, x)) ⁻¹' A, f y ∂μ) ≤ D) :
    q * (∫ y in S, f y ∂μ) ≤ ν.real univ * D := by
  let F := A.indicator (fun p : Y × X => f p.1)
  have hi : Integrable F (μ.prod ν) := (hf.comp_fst ν).indicator hA
  have h₁ (y : Y) : (∫ x, F (y, x) ∂ν) = ν.real (Prod.mk y ⁻¹' A) * f y := by
    refine (integral_congr_ae (f := fun x => F (y, x))
      (g := (Prod.mk y ⁻¹' A).indicator (fun _ => f y)) (ae_of_all _ fun _ => rfl)).trans ?_
    rw [integral_indicator_const _ (measurable_prodMk_left hA), smul_eq_mul]
  have h₂ (x : X) : (∫ y, F (y, x) ∂μ) ≤ D := by
    refine (integral_congr_ae (f := fun y => F (y, x))
      (g := ((fun y => (y, x)) ⁻¹' A).indicator f) (ae_of_all _ fun _ => rfl)).trans_le ?_
    rw [integral_indicator (measurable_prodMk_right hA)]
    exact hD x
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ y in S, ∫ x, F (y, x) ∂ν ∂μ := by
      apply integral_mono_ae ((hf.const_mul _).integrableOn) hi.integral_prod_left.integrableOn
      filter_upwards [ae_restrict_of_ae hq, ae_restrict_mem hs] with y hy hys
      rw [h₁]
      exact mul_le_mul_of_nonneg_right (hy hys) (hn y)
    _ ≤ ∫ y, ∫ x, F (y, x) ∂ν ∂μ :=
      setIntegral_le_integral hi.integral_prod_left (ae_of_all _ fun y => by
        change 0 ≤ ∫ x, F (y, x) ∂ν
        rw [h₁]
        exact mul_nonneg ENNReal.toReal_nonneg (hn y))
    _ = ∫ x, ∫ y, F (y, x) ∂μ ∂ν := integral_integral_swap hi
    _ ≤ ∫ _ : X, D ∂ν := integral_mono hi.integral_prod_right (integrable_const _) h₂
    _ = _ := by rw [integral_const, smul_eq_mul]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]
  [FiniteDimensional ℝ X] (ν : Measure X) [IsAddHaarMeasure ν]
  {R r : ℝ} {a b : Y → X}

/-- Cost of a close pair from a common-window estimate at arbitrary
centers. The exponent three is supplied by the physical dimension. -/
theorem close_pair_cover (hdim : Module.finrank ℝ X = 3)
    (hr : 0 < r) (hr' : r ≤ 1) (ma : Measurable a) (mb : Measurable b)
    (ha : ∀ᵐ y ∂μ, ‖a y‖ ≤ R) (hf : Integrable f μ) (hn : ∀ y, 0 ≤ f y)
    (hD : ∀ x : X, (∫ y in {y | a y ∈ ball x (2*r) ∧ b y ∈ ball x (2*r)}, f y ∂μ) ≤ D) :
    (r ^ 3 * ν.real (ball 0 1)) * (∫ y in {y | dist (a y) (b y) < r}, f y ∂μ) ≤
      ν.real (ball 0 (R+1)) * D := by
  let τ := ν.restrict (ball 0 (R+1))
  have hτ : IsFiniteMeasure τ := ⟨by
    unfold τ
    rw [restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let A := {p : Y × X | a p.1 ∈ ball p.2 (2*r) ∧ b p.1 ∈ ball p.2 (2*r)}
  have hA : MeasurableSet A :=
    (measurableSet_lt ((ma.comp measurable_fst).dist measurable_snd) measurable_const).inter
      (measurableSet_lt ((mb.comp measurable_fst).dist measurable_snd) measurable_const)
  rw [← measureReal_restrict_apply_univ (μ := ν) (ball 0 (R+1))]
  refine integral_cover (ν := τ) hf hn (measurableSet_lt (ma.dist mb) measurable_const) hA ?_ hD
  filter_upwards [ha] with y hy
  intro hy'
  change dist (a y) (b y) < r at hy'
  have hsub : ball (a y) r ⊆ (Prod.mk y ⁻¹' A) ∩ ball 0 (R+1) := by
    intro x hx
    have hxa := mem_ball.mp hx
    have hax := (dist_comm (a y) x).trans_lt hxa
    refine ⟨⟨mem_ball.mpr (by linarith), mem_ball.mpr ?_⟩, mem_ball.mpr ?_⟩
    · linarith [dist_triangle_left (b y) x (a y), dist_comm (b y) (a y)]
    · linarith [dist_triangle x (a y) 0, dist_zero_right (a y)]
  rw [measureReal_restrict_apply (measurable_prodMk_left hA)]
  refine le_trans ?_ (measureReal_mono (μ := ν) hsub
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne)
  rw [Measure.real, Measure.real, addHaar_ball_of_pos ν (a y) hr, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 3)]

end UniqueCFT.Probe
end
