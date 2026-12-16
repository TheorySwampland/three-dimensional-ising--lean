module

public import UniqueCFT.Lattice.Observation.Array

/-!
A pinned small-window moment estimate under the actual external law.
Working first on the input-spin and Gaussian coupling lets the local signal
restriction be chosen independently for each model coordinate.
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

/-- Both signs of the likelihood moment for either choice of terminal spin. -/
theorem ArrayGeometry.pinned_moments
    (geom : ArrayGeometry S J H x R v s)
    (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L) (hε : ε ≤ 1)
    (hsmall : ε ≤ gradientThreshold 2) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a) (hw : Signal.Orthogonal w)
    (hvis : InteractionRange v a s (L * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
    (hm : ∀ i, ‖v i‖ ^ 2 + ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (mH : ∀ j, Measurable fun b => H b j)
    (hp : 1 ≤ p) (hsm : 4 * ε ≤ gradientThreshold p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (b : Bool) :
    let Γ := (inputLaw a).prod (stdGaussian E)
    let F := conditionalDensity (fun z => pinnedLaw J (H z) x b)
      (Signal.linear w (spin (R ∘ (Subtype.val : ↥S → ↥D))))
    RpowBound Γ F p (momentCost p A) ∧ RpowBound Γ F (-p) (momentCost p A) := by
  let l := geom.readout hd hL hε hsmall hs ht hv ha hw hvis hdiam hm hi
  have ho : l.Avoids x := geom.far
  have h := l.terminal hp hε hsm hA hArm hs
    (fun i => (mH i).comp (measurable_report _)) x ho b
  have hr := (report_preserving a).prod (MeasurePreserving.id (stdGaussian E))
  have mf := measurable_conditionalDensity (fun z => pinnedLaw J (H z) x b)
    (Signal.linear w (spin (R ∘ (Subtype.val : ↥S → ↥D)))) (measurable_pinnedLaw J x mH b)
  exact ⟨moment_of_realization hr mf h.1, moment_of_realization hr mf h.2⟩

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] in
theorem interactionRange_self (ha : Signal.Orthogonal a)
    (hL : 2 ≤ L) (ht : 1 ≤ t) : InteractionRange a a t (L * t) := by
  intro i j hij k l hik hjl
  have hi : i = k := by_contra fun h => hik (ha h)
  have hj : j = l := by_contra fun h => hjl (ha h)
  rw [← hi, ← hj]
  exact hij.trans (mul_le_mul_of_nonneg_right hL (zero_le_one.trans ht))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem extendDirection_smul (w : ↥S → E) (c : ℝ) (i : ↥D) :
    extendDirection (fun j => c • w j) i = c • extendDirection w i := by
  by_cases hi : i ∈ S <;> simp [extendDirection, hi]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_extendDirection_scaled (w : ↥S → E) (i : ↥D) (hp : 0 ≤ p) :
    ‖extendDirection (fun j => √(2 * p) • w j) i‖ ^ 2 =
      2 * p * ‖extendDirection w i‖ ^ 2 := by
  rw [extendDirection_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

end UniqueCFT.Observation.Gibbs
end
