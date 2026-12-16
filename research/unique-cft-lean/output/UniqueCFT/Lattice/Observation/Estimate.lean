module

public import UniqueCFT.Lattice.Observation.Readout
public import UniqueCFT.Observation.Erasure.Estimate
import Mathlib.Tactic.Ring

/-!
A common dose threshold for all positive, inverse, and amplified moments
used in a two-replica erasure estimate. The observation spaces for the
ordinary and amplified local views can differ.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real Filter Gaussian Overlap Erasure

variable {B ι E V : Type*} [MeasurableSpace B] [Fintype ι] [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to make the dose small for the largest requested order. -/
def erasureTolerance (p : ℝ) : ℝ := min 1 (gradientThreshold (8 * p) / 4)

theorem erasureTolerance_pos {p : ℝ} (hp : 1 < p) : 0 < erasureTolerance p :=
  lt_min zero_lt_one (div_pos (gradientThreshold_pos (by linarith)) (by norm_num))

theorem gradientThreshold_anti {p q : ℝ} (hp : 1 ≤ p) (hq : p ≤ q) :
    gradientThreshold q ≤ gradientThreshold p := by
  have := zero_lt_one.trans_le hp
  unfold gradientThreshold
  gcongr

theorem erasureTolerance_small {ε p q : ℝ} (he : ε ≤ erasureTolerance p)
    (hq : 1 ≤ q) (hqp : q ≤ 8 * p) : 4 * ε ≤ gradientThreshold q :=
  le_trans (by linarith only [he.trans (min_le_right _ _)]) (gradientThreshold_anti hq hqp)

/-- The constant for the likelihood and overlap comparisons, independent
of the number of observed or unobserved sites. -/
def erasureCost (p A K : ℝ) : ℝ :=
  1 + max K (max (momentCost (8 * p) A) (momentCost 2 A))

variable {ν : CriticalState} {ρ : Measure B} [IsProbabilityMeasure ρ]
    {J : V → V → ℝ} {H : B → V → ℝ} {R : ι → V} {v : ι → E}
    {s ε p A K : ℝ} {g : B × E → ℝ}

/-- The two model densities are supplied by ordinary and amplified local
readouts. The input density can be supplied independently, for example
with a different mesh size and another coordinate grid. -/
theorem local_estimates (hp : 1 < p) (he : ε ≤ erasureTolerance p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s)
    (mH : ∀ j, Measurable fun b => H b j)
    (d : LocalReadout ν ρ J H R v s ε)
    (d' : LocalReadout ν ρ J H R (fun i => √(2 * p) • v i) s ε)
    (x : V) (hx : d.Avoids x) (hx' : d'.Avoids x)
    (hg : IsDensity (ρ.prod (stdGaussian E)) g)
    (hg₁ : RpowBound (ρ.prod (stdGaussian E)) g (4 * p) K)
    (hg₂ : RpowBound (ρ.prod (stdGaussian E)) g (-(4 * p)) K) :
    (pinnedExperiment J x R v H mH).Estimates ρ g p (erasureCost p A K) := by
  have hε := he.trans (min_le_left _ _)
  have h8 : 1 ≤ 8 * p := by linarith
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have h b := d.terminal h8 hε (erasureTolerance_small he h8 le_rfl) hA hArm hs mH x hx b
  have hh (b : Bool) := (d'.terminal h2 hε
    (erasureTolerance_small he h2 (by linarith)) hA hArm hs mH x hx' b).1
  have hsml : Signal.linear (fun i => √(2 * p) • v i) (spin R) =
      (fun σ => √(2 * p) • Signal.linear v (spin R) σ) :=
    funext fun σ => Signal.linear_smul (spin R) v _ σ
  simp only [hsml] at hh
  let L := max K (max (momentCost (8 * p) A) (momentCost 2 A))
  have hK : K ≤ L := le_max_left _ _
  have hL : momentCost (8 * p) A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL' : momentCost 2 A ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  exact Experiment.estimates_of_moments (pinnedExperiment J x R v H mH) hp hg
    (hg₁.mono hK) (hg₂.mono hK)
    ((h true).1.mono hL) ((h true).2.mono hL) ((h false).1.mono hL) ((h false).2.mono hL)
    ((hh true).mono hL') ((hh false).mono hL')

/-- Full moment inputs for a mismatched Gibbs readout. The exterior fields
may depend on the same data. Neither the vertex sets nor the microscopic
scales of the input and model have to coincide. -/
theorem local_estimates_field {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]
    {ν' : CriticalState} {J' : U → U → ℝ} {H' : B → U → ℝ} {R' : κ → U} {v' : κ → E}
    {s' ε' A' : ℝ} {Q : B → (U → Bool) → ℝ}
    (hp : 1 < p) (he : ε ≤ erasureTolerance p) (he' : ε' ≤ erasureTolerance p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s)
    (hA' : 0 ≤ A') (hArm' : ArmError ν' A') (hs' : 1 ≤ s')
    (mH : ∀ j, Measurable fun b => H b j)
    (d : LocalReadout ν ρ J H R v s ε)
    (d' : LocalReadout ν ρ J H R (fun i => √(2 * p) • v i) s ε)
    (x : V) (hx : d.Avoids x) (hx' : d'.Avoids x)
    (input : LocalReadout ν' ρ J' H' R' v' s' ε')
    (mQ : ∀ σ, Measurable fun b => Q b σ) (hQ : ∀ b, Q b = prior J' (H' b)) :
    let g := Mixture.conditionalDensity Q (Signal.linear v' (spin R'))
    (pinnedExperiment J x R v H mH).Estimates ρ g p
      (erasureCost p A (momentCost (4 * p) A')) := by
  have h₀ (b : B) (σ) : 0 ≤ Q b σ := by rw [hQ b]; exact prior_nonneg _ _ _
  have h₁ (b : B) : ∑ σ, Q b σ = 1 := by rw [hQ b]; exact prior_sum _ _
  have h4 : 1 ≤ 4 * p := by linarith
  have h := input.real_field h4 (he'.trans (min_le_left _ _))
    (erasureTolerance_small he' h4 (by linarith)) hA' hArm' hs' mQ hQ
  exact local_estimates hp he hA hArm hs mH d d' x hx hx'
    (Mixture.isDensity_conditionalDensity ρ Q _ mQ h₀ h₁) h.1 h.2

end UniqueCFT.Observation.Gibbs
end
