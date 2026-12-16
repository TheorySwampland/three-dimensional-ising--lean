module

public import UniqueCFT.Lattice.Observation.ArrayMoment

/-!
All erasure moment estimates from deterministic array hypotheses.
The input may live on a different grid and uses its own microscopic
window radius. The model dose includes the amplified overlap probe.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real Filter Gaussian Overlap Erasure Mixture
open scoped RealInnerProductSpace Classical

variable {B E V : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D I : Finset Site} {S : Finset ↥D} {J : V → V → ℝ} {H : B → V → ℝ}
    {x : V} {R : ↥D ↪ V} {v : ↥D → B} {a : ↥I → B} {w : ↥S → E} {s : ℝ}

variable [Fintype V] [DecidableEq V] [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : CriticalState} {t L ε d p A : ℝ}

variable {U : Finset ↥I} {u : ↥U → E}

/-- Moment estimates for a pinned pair against a mismatched finite input.
No analytic assumption on an unknown posterior density is needed. -/
theorem ArrayGeometry.estimates
    (geom : ArrayGeometry S J H x R v s)
    (hd : DoseThreshold ν L (erasureTolerance p) d)
    (hp : 1 < p) (hL : 2 ≤ L) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hA : 0 ≤ A) (hArm : ArmError ν A)
    (mH : ∀ j, Measurable fun b => H b j)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hw : Signal.Orthogonal w) (hu : Signal.Orthogonal u)
    (hvis : InteractionRange v a s (L * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
    (hdiam' : ∀ i j : ↥U, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * t)
    (hm : ∀ i, ‖v i‖ ^ 2 + 2 * p * ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 + ‖extendDirection u k‖ ^ 2 ≤ d / varianceScale ν t) :
    let g := conditionalDensity (exteriorPrior a)
      (Signal.linear u (spin (Subtype.val : ↥U → ↥I)))
    (pinnedExperiment J x (R ∘ (Subtype.val : ↥S → ↥D)) w H mH).Estimates
      (inputLaw a) g p (erasureCost p A (momentCost (4 * p) A)) := by
  let ε := erasureTolerance p
  have hε : ε ≤ 1 := min_le_left _ _
  have he : 0 < ε := erasureTolerance_pos hp
  have h₂ : 4 * ε ≤ gradientThreshold 2 :=
    erasureTolerance_small le_rfl (by norm_num) (by linarith)
  have h₂' : ε ≤ gradientThreshold 2 := by linarith
  have h4 : 1 ≤ 4 * p := by linarith
  have h8 : 1 ≤ 8 * p := by linarith
  have h4' := erasureTolerance_small (ε := ε) (p := p) le_rfl h4 (by linarith)
  have h8' := erasureTolerance_small (ε := ε) (p := p) le_rfl h8 le_rfl
  have ha' (k) : ‖a k‖ ^ 2 ≤ d / varianceScale ν t :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hi k)
  have hm₁ (i) : ‖v i‖ ^ 2 + ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s :=
    (add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ 2 * p)) _).trans
      (hm i)
  have hm₂ (i) : ‖v i‖ ^ 2 + ‖extendDirection (fun j => √(2 * p) • w j) i‖ ^ 2 ≤
      d / varianceScale ν s := by
    rw [norm_extendDirection_scaled _ _ (by linarith)]
    exact hm i
  have h b := geom.pinned_moments hd hL hε h₂' hs ht hv ha hw hvis hdiam hm₁ ha'
    mH h8 h8' hA hArm b
  have h' (b : Bool) := (geom.pinned_moments hd hL hε h₂' hs ht hv ha
    (hw.smul (fun _ => √(2 * p))) hvis hdiam hm₂ ha' mH (by norm_num : (1 : ℝ) ≤ 2) h₂
    hA hArm b).1
  have hsml : Signal.linear (fun j => √(2 * p) • w j) (spin (R ∘ Subtype.val)) =
      (fun σ => √(2 * p) • Signal.linear w (spin (R ∘ Subtype.val)) σ) :=
    funext fun σ => Signal.linear_smul _ _ _ σ
  simp only [hsml] at h'
  have hq := moments_of_grid_arrays hd hL hε h4 h4' h₂' hA hArm ht ht ha ha hu
    (interactionRange_self ha hL ht) hdiam' hi ha'
  let K := max (momentCost (4 * p) A) (max (momentCost (8 * p) A) (momentCost 2 A))
  have hK : momentCost (4 * p) A ≤ K := le_max_left _ _
  have hL₁ : momentCost (8 * p) A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : momentCost 2 A ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  exact Experiment.estimates_of_moments _ hp
    (isDensity_conditionalDensity (inputLaw a) (exteriorPrior a) _
      (measurable_exteriorPrior a) (exteriorPrior_nonneg a) (exteriorPrior_sum a))
    (hq.1.mono hK) (hq.2.mono hK)
    ((h true).1.mono hL₁) ((h true).2.mono hL₁) ((h false).1.mono hL₁) ((h false).2.mono hL₁)
    ((h' true).mono hL₂) ((h' false).mono hL₂)

end UniqueCFT.Observation.Gibbs
end
