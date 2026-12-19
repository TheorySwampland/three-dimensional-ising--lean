module

public import UniqueCFT.Lattice.Signed.Parity
import Mathlib.Tactic.Positivity

/-! A separating finite spin record lets two exterior estimates
multiply, including when both readings are odd under a mirror. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Mixing

open Filter MeasureTheory UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Entropy.Transfer (Separates)
open scoped Topology

variable {ν : CriticalState} {F G : SpinConfiguration → ℝ} {S T W : Finset Site}
    {a b : ℝ}

/-- Test the centered prediction against its own sign to estimate its
first absolute moment with the full exterior mixing gain. -/
theorem projection_cost (lf : SpinLocal S F) (ha : 0 ≤ a)
    (hf : ∀ H, SpinLocal W H → |spinCov ν F H| ≤ a * spinL1 ν H) :
    spinL1 ν (fun σ => recordPrediction ν.val S W F σ - ∫ τ, F τ ∂ν.val.toMeasure) ≤ a := by
  let P := recordPrediction ν.val S W F
  let c := ∫ τ, F τ ∂ν.val.toMeasure
  let H := fun σ => if 0 ≤ P σ - c then (1 : ℝ) else -1
  have lp : SpinLocal W P := recordPrediction_local _ _ _ _
  have lh : SpinLocal W H := by
    intro σ τ he
    simp only [H, lp σ τ he]
  have he (σ) : |P σ - c| = (P σ - c) * H σ := by
    unfold H
    split
    · exact (abs_of_nonneg ‹_›).trans (mul_one _).symm
    · rw [abs_of_neg (lt_of_not_ge ‹_›), mul_neg_one]
  have h₁ : spinL1 ν H ≤ 1 := spinL1_le_one ν lh (fun σ => by unfold H; split <;> simp)
  refine le_trans (b := spinCov ν F H) ?_
    ((le_abs_self _).trans ((hf H lh).trans (mul_le_of_le_one_right ha h₁)))
  apply le_of_eq
  change (∫ σ, |P σ - c| ∂ν.val.toMeasure) = _
  simp only [he, sub_mul]
  rw [integral_sub ((lp.mul lh).integrable ν.val) ((lh.integrable ν.val).const_mul c),
    integral_const_mul]
  exact congrArg (fun t => t - c * ∫ σ, H σ ∂ν.val.toMeasure) (recordPrediction_pair ν.val lf lh)

/-- Combining exterior inequalities on opposite sides of a separating
record multiplies their constants. -/
theorem two_sided (hsep : Separates ν.val S W T) (lf : SpinLocal S F) (lg : SpinLocal T G)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ H, SpinLocal W H → |spinCov ν F H| ≤ a * spinL1 ν H)
    (hg : ∀ H, SpinLocal W H → |spinCov ν G H| ≤ b * spinL1 ν H) :
    |spinCov ν F G| ≤ a * b := by
  let c := ∫ τ, F τ ∂ν.val.toMeasure
  have lc : SpinLocal W (fun _ => c) := fun _ _ _ => rfl
  have lp := recordPrediction_local ν.val S W F
  have h := (hg _ (lp.sub lc)).trans
    (mul_le_mul_of_nonneg_left (projection_cost lf ha hf) hb)
  have hz : spinCov ν (fun _ => c) G = 0 := by
    simp [spinCov, integral_const_mul]
  rwa [spinCov_symm, spinCov_sub_left ν lp lc lg, spinCov_predict_left ν hsep lf lg, hz,
    sub_zero, mul_comm b a] at h

end StressTensor.IsingIII.Covariance.Template.Mixing
end
