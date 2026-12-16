module

public import UniqueCFT.Lattice.Observation.Ratio
public import UniqueCFT.Observation.SignalRatioAverage
import Mathlib.Tactic.Ring

/-!
Gaussian projection directly on the log likelihood ratio of the two
terminal signs. This avoids any choice of compensating field. The signal
shift may depend measurably on the entire external record.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Graph V L) {H : B → V → ℝ} (mH : ∀ i, Measurable fun b => H b i)
    (x : V) (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {v c C K p : ℝ}

variable {ρ : Measure B} [IsProbabilityMeasure ρ]

include hw mH in
/-- Bessel's inequality for the expected single-site hit probabilities.
The cross-ratio bound can be verified before revealing the interior noise. -/
theorem sum_sq_hit_le {S T : Finset V} (hx : x ∈ S) (hr : ∀ i, r i ∈ T)
    (hC : 0 < C)
    (hcross : ∀ᵐ b ∂ρ, Mixing.CrossRatioBound (Mixing.blockWeight
      (coupling G) (H b) S T) C) (a : B → E) (ma : Measurable a) :
    (∑ i, ‖w i‖ ^ 2 *
      (∫ z : B × E, opposite (coupling G)
        (H z.1 + Gibbs.field r w (z.2 + a z.1)) x (hit G x {r i})
          ∂ρ.prod (stdGaussian E)) ^ 2) ≤ (Real.log C) ^ 2 / 4 := by
  let P := fun b => pinnedLaw (coupling G) (H b) x true
  let Q := fun b => pinnedLaw (coupling G) (H b) x false
  have hb := hw.sum_sq_integral_meanGap_average_le P Q (Gibbs.spin r) (Gibbs.spin r) a
    (measurable_pinnedLaw _ _ mH true) (measurable_pinnedLaw _ _ mH false) ma ρ
    (fun _ => pinnedLaw_nonneg _ _ _ _) (fun _ => pinnedLaw_sum _ _ _ _)
    (fun _ => pinnedLaw_nonneg _ _ _ _) (fun _ => pinnedLaw_sum _ _ _ _)
    (C := Real.log C) (hcross.mono fun _ h => pinned_logRatio_le hx h hC hr w)
  simp only [P, Q, meanGap_eq_hit _ _ _ _ hw, integral_const_mul, mul_pow] at hb
  rw [le_div_iff₀ (by norm_num), Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hb
  ring

end UniqueCFT.Erasure
end
