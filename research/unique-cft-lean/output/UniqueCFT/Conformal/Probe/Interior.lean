module

public import UniqueCFT.Conformal.Probe.Path
public import UniqueCFT.Conformal.Probe.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local regularity on configurations separated from collisions and the
observation boundary. The endpoint modulus includes one whole mesh, so
the hypotheses apply to the actual piecewise constant lattice kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- Mesh-scale information needed on a single interior trajectory.
The same constant can be taken as the maximum of the finitely many
interior bounds at a fixed order and a fixed separation. -/
structure Interior (μ : Measure X) (e : I → X) (v : ℝ → X → I → ℝ)
    (f : X → ℝ) (α : ℝ → X) (C r h : ℝ) : Prop where
  integrable : LocallyIntegrable f μ
  tangent : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (vector e (v t (α t))) t
  continuous : ContinuousOn (fun t => vector e (v t (α t))) (Icc 0 1)
  measurable : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Measurable fun y => v t y i
  bounded : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (α t) r, |f y| ≤ C
  speed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |v t (α t) i| ≤ C
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ y ∈ ball (α t) r,
    |v t (α t) i - v t y i| ≤ C * dist y (α t)
  step : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ y ∈ ball (α t) r, |centered h (e i) f y| ≤ C
  first : ∀ y ∈ ball (α 0) r, |f y - f (α 0)| ≤ C * (dist y (α 0) + h)
  last : ∀ y ∈ ball (α 1) r, |f y - f (α 1)| ≤ C * (dist y (α 1) + h)

variable (μ : Measure X) [IsAddHaarMeasure μ] {C r ε : ℝ}

/-- First choose the test width inside a fixed good domain. Then choose
a uniform positive threshold for the microscopic mesh. -/
theorem interior_threshold (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε)
    (e : I → X) (he : ∀ i, ‖e i‖ ≤ 1) :
    ∃ φ : ContDiffBump (0 : X), 2 * φ.rOut ≤ r ∧
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      ∀ (f : X → ℝ) (α : ℝ → X) (v : ℝ → X → I → ℝ),
        Interior μ e v f α C r h →
        Integrable (sample h e v f α) (timeLaw.prod (shiftLaw μ φ)) →
        |f (α 1) - f (α 0) - ∫ p, sample h e v f α p ∂timeLaw.prod (shiftLaw μ φ)| ≤ ε := by
  let η := ε / (2 + Fintype.card I * (2 * C))
  have hη : 0 < η := by unfold η; positivity
  let s := min (r / 2) (η / (2 * C + 1))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs' : 2 * s ≤ r := by linarith [show s ≤ r / 2 from min_le_left _ _]
  have hsmall : C * (s + s) ≤ η := by
    have h : s ≤ η / (2 * C + 1) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * C + 1)).mp h]
  let φ : ContDiffBump (0 : X) := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  obtain ⟨d, hd, hu⟩ := path_uniform μ φ hC hη e he
  refine ⟨φ, hs', min d s, lt_min hd hs, ?_⟩
  intro h hh hh' f α v hfm hi
  obtain ⟨hhd, hhs⟩ := le_min_iff.mp hh'
  have sub (x : X) : ball x φ.rOut ⊆ ball x r := ball_subset_ball (show s ≤ r by linarith)
  have herr (x y : X) (hy : y ∈ ball x φ.rOut) : C * (dist y x + h) ≤ η :=
    (mul_le_mul_of_nonneg_left (add_le_add (mem_ball.mp hy).le hhs) hC).trans hsmall
  refine (hu h hh hhd f α v hfm.integrable hfm.tangent hfm.continuous hfm.measurable
    (fun t ht y hy => hfm.bounded t ht y (closedBall_subset_closedBall hs' hy))
    hfm.speed ?_ (fun t ht i y hy => hfm.step t ht i y (sub _ hy))
    (fun y hy => (hfm.first _ (sub _ hy)).trans (herr _ y hy))
    (fun y hy => (hfm.last _ (sub _ hy)).trans (herr _ y hy)) hi).trans ?_
  · intro t ht i y hy
    refine (hfm.velocity t ht i y (sub _ hy)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) hC).trans (herr _ y hy)
  · have h : η * (2 + Fintype.card I * (2 * C)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

/-- An integral test at every sufficiently small mesh. The domain Y can
incorporate both the exterior report and the starting configuration. -/
theorem tested_of_interior (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε)
    (e : I → X) (he : ∀ i, ‖e i‖ ≤ 1) :
    ∃ φ : ContDiffBump (0 : X), 2 * φ.rOut ≤ r ∧
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      ∀ {Y : Type*} [MeasurableSpace Y] {κ : Measure Y} [IsFiniteMeasure κ],
      ∀ (f : Y → X → ℝ) (α : Y → ℝ → X) (v : ℝ → X → I → ℝ) (G : Set Y) (A : ℝ),
      MeasurableSet G →
      (∫ y in Gᶜ, (f y (α y 1) - f y (α y 0)) ^ 2 ∂κ) ≤ ε →
      (∀ᵐ y ∂κ.restrict G, Interior μ e v (f y) (α y) C r h) →
      MemLp (fun z => sample h e v (f z.1) (α z.1) z.2) 2
        ((κ.restrict G).prod (timeLaw.prod (shiftLaw μ φ))) →
      (∀ᵐ p ∂timeLaw.prod (shiftLaw μ φ), (∫ y in G, sample h e v (f y) (α y) p ^ 2 ∂κ)
        ≤ A + ε) →
      Tested κ (timeLaw.prod (shiftLaw μ φ)) (fun y => f y (α y 1) - f y (α y 0)) A ε := by
  obtain ⟨φ, hφ, d, hd, hu⟩ := interior_threshold μ hC hr hε e he
  refine ⟨φ, hφ, d, hd, ?_⟩
  intro h hh hh' Y _ κ _ f α v G A hG htail hinter hV hcost
  refine ⟨G, hG, htail, _, hV, ?_, hcost⟩
  filter_upwards [hinter, (hV.integrable (by norm_num)).prod_right_ae] with y hy hiy
  exact hu h hh hh' _ _ _ hy hiy

end UniqueCFT.Probe
end
