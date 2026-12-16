module

public import UniqueCFT.Observation.Collision.Channel
import Mathlib.Tactic.Linarith

/-!
# Collision bound

The single-site, pair, and isolated-triple predictions imply the
uniform estimate on the derivative of every conditional moment.
Only finitely many local window experiments are needed for any fixed
separation threshold, and the constants are independent of that threshold.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Signals.Channels

open MeasureTheory

variable {X B Ω : Type*} [PseudoMetricSpace X] [Fintype Ω] {N n : ℕ}
    {S : Signals Ω X} {g : Geometry} {p : B → Ω → ℝ} {v : X → ℝ} {H P : ℝ}
    (hs : S.Channels g p v P N) (hv : Velocity v H)

include hs hv

/-- All seven branch estimates, including the reference term, use only
the four local bounds. -/
theorem projected (ε : ℝ) : S.Projected g p v ε H P N := by
  intro b y hy
  obtain ⟨n, l, x, h, rfl⟩ := hy
  have hl := h.2
  cases b with
  | single =>
    rw [S.observable_residual g v (show ¬ (Branch.single (N := N)).correction from id)]
    exact hs.predict_single hv _ (Or.inl rfl) le_rfl
  | cancellation d =>
    exact hs.predict_correction hv _ hl.2 hl.1.2.1
  | pair d =>
    rw [S.observable_residual g v (show ¬ (Branch.pair d).correction from id)]
    have ha : g.A * dist (x (l 0)) (x (l 1)) < g.s.l :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left dist_nonneg (by linarith [g.large])) g.A_pos.le) hl.1.2.1
    exact hs.predict_pair hv _ (Or.inl rfl) hl.2.2 hl.1.2.1 ha
      (g.pairWidth_outer dist_nonneg hl.1.2.1)
  | crowdedPair d u =>
    rw [S.observable_residual g v (show ¬ (Branch.crowdedPair d u).correction from id)]
    have hthird := hl.1.2.2.1
    have ha := (hl.2.2.1.2.2 _ hthird.1 hthird.2.1).2.trans_le hl.2.2.2.2.2
    have hr := div_le_div_of_nonneg_right (g.pairWidth_le (g.s.width_pos u) ha)
      (by norm_num : (0 : ℝ) ≤ 4)
    exact hs.predict_pair hv _ (Or.inr ⟨u, rfl⟩) hl.2.2.2.1 hl.1.2.1 ha hr
  | crowdedSingle d =>
    rw [S.observable_residual g v (show ¬ (Branch.crowdedSingle d).correction from id)]
    have hr : g.s.width d / (g.A * (g.A + 1)) ≤ g.s.width d / 2 :=
      div_le_div_of_nonneg_left (g.s.width_pos _).le (by norm_num) (by nlinarith [g.large])
    exact hs.predict_single hv _ (Or.inr ⟨d, rfl⟩) hr
  | triple d u =>
    rw [S.observable_residual g v (show ¬ (Branch.triple d u).correction from id)]
    exact hs.predict_triple hv _ (Or.inl rfl) hl.2.2.1 hl.2.2.2 hl.1.2.1
      (hl.1.1.2 _ hl.1.2.2.1.1) (g.span_small hl.1.2.1 hl.1.2.2.2).le
      (half_le_self g.s.pos.le)
  | crowdedTriple d u t =>
    rw [S.observable_residual g v (show ¬ (Branch.crowdedTriple d u t).correction from id)]
    exact hs.predict_triple hv _ (Or.inr ⟨t, rfl⟩) hl.2.2.2.2.1 hl.2.2.2.2.2.1 hl.1.2.1
      (hl.1.1.2 _ hl.1.2.2.1.1) (hl.2.2.1.trans hl.2.2.2.2.2.2.2) le_rfl

variable [MeasurableSpace X] [MeasurableSpace B]

theorem conditional (ε : ℝ) : (S.terms p v n).Conditional g ε p S.ξ H P N :=
  (hs.projected hv ε).conditional

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [BorelSpace X]
    [SecondCountableTopology X] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {μ : Measure X} [IsFiniteMeasure μ] {ε c K Q C : ℝ}

/-- The scalar transport estimate for a signal and a reference two-point
derivative. Constants depend on the volume and local estimates but not
on `N`, `ε` or `n`. -/
theorem bound (hr : (S.terms p v n).Regular ρ μ) (hcov : g.s.Covers ε N)
    (hk : ∀ x y, S.pair x y = -S.pair y x)
    (mp : ∀ t, Measurable (fun x => p x t)) (hp : ∀ x t, 0 ≤ p x t)
    (hp1 : ∀ x, ∑ t, p x t = 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hC : 1 ≤ C) (hL : labelConstant K c ≤ C) (hQ : Q ^ 3 * P ≤ C)
    (hw : g.Windows ρ p S.ξ μ c K N) (hvol : VolumeBound g.s μ Q) :
    lpNorm ((S.terms p v n).derivative ε) 2 (ρ.prod (locations μ n)) ≤
      H * g.s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * g.s.target n :=
  Terms.Conditional.bound (hs.conditional hv ε) hr hcov (fun z i j _ => S.terms_skew p v hk z i j)
    mp hp hp1 hc hK hv.nonneg hs.nonneg hC hL hQ hw hvol

end UniqueCFT.Observation.Collision.Signals.Channels
end
