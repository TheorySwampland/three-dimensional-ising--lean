module

public import UniqueCFT.Entropy.FiniteChain.Score
public import UniqueCFT.Entropy.Purification.Duality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two complementary tests for the vector-state resolvent

A one-dimensional auxiliary factor suffices. The direct and reciprocal
variational problems each give a lower bound at a fixed trial. Their
weighted sum is exactly the squared norm of the source vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.Purification
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def sample (ξ y z : H) (t : ℝ) : ℝ :=
  2 * (⟪ξ,y⟫_ℂ).re - (t * ‖y‖^2 + ‖z‖^2)

def source (Ω : H) : Space Unit H := WithLp.toLp 2 (fun _ => Ω)

abbrev DualTest (M : VonNeumannAlgebra H) := ↥(intertwiners Unit M)

def direct (M : VonNeumannAlgebra H) (Ω ξ : H) (t : ℝ) (X : M) : ℝ :=
  sample ξ (X.val ξ) (star X.val Ω) t

def reciprocal (M : VonNeumannAlgebra H) (Ω ξ : H) (t : ℝ) (Y : DualTest M) : ℝ :=
  2 * (⟪ξ, Y.val (source Ω)⟫_ℂ).re -
    (t⁻¹ * ‖Y.val (source Ω)‖^2 + ‖Y.val.adjoint ξ‖^2)

def value (M : VonNeumannAlgebra H) (Ω ξ : H) (t : ℝ) : ℝ :=
  FiniteChain.score M (expect ξ) (expect Ω) t

def complement (M : VonNeumannAlgebra H) (Ω ξ : H) (t : ℝ) : ℝ :=
  ⨆ Y, reciprocal M Ω ξ t Y

variable (M : VonNeumannAlgebra H) (Ω ξ : H) {t : ℝ}

omit [CompleteSpace H] in
private theorem scalar_bound (x y : H) (z : ℝ) (ht : 0 < t) :
    2 * (⟪x,y⟫_ℂ).re - (t * ‖y‖^2 + z^2) ≤ ‖x‖^2/t := by
  have he : (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  apply (le_div_iff₀ ht).mpr
  linarith only [mul_le_mul_of_nonneg_right he ht.le, sq_nonneg (‖x‖-t*‖y‖),
    mul_nonneg ht.le (sq_nonneg z)]

theorem direct_bound (ht : 0 < t) (X : M) : direct M Ω ξ t X ≤ ‖ξ‖^2/t :=
  scalar_bound _ _ _ ht

theorem reciprocal_bound (ht : 0 < t) (Y : DualTest M) :
    reciprocal M Ω ξ t Y ≤ ‖ξ‖^2/t⁻¹ :=
  scalar_bound _ _ _ (inv_pos.mpr ht)

theorem value_eq (t : ℝ) : value M Ω ξ t = ⨆ X, direct M Ω ξ t X := by
  unfold value FiniteChain.score
  apply iSup_congr
  intro X
  rw [direct, sample, expect_star_mul, inner_self_eq_norm_sq_to_K]
  have hh : expect Ω (X.val * star X.val) = ⟪star X.val Ω,star X.val Ω⟫_ℂ := by
    simpa only [star_star] using expect_star_mul Ω (star X.val) (star X.val)
  rw [hh, inner_self_eq_norm_sq_to_K, expect_apply]
  simp [sq]

theorem direct_score (t : ℝ) :
    directScore M ξ (source Ω) ξ t 1 = value M Ω ξ t := by
  rw [directScore, value_eq]
  apply iSup_congr
  intro X
  rw [direct, sample, one_mul, PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
  rfl

theorem reciprocal_score (t : ℝ) :
    dualScore M ξ (source Ω) ξ t⁻¹ 1 = complement M Ω ξ t := by
  rw [dualScore, complement]
  apply iSup_congr
  intro Y
  rw [reciprocal, one_mul]

theorem balance (ht : 0 < t) :
    t * value M Ω ξ t + t⁻¹ * complement M Ω ξ t = ‖ξ‖^2 := by
  have hh := score_duality ξ (source Ω) (one_mem M) ht one_pos
  rw [one_apply_eq_self, one_pow, one_div, direct_score, reciprocal_score] at hh
  exact hh

theorem direct_le (ht : 0 < t) (X : M) : direct M Ω ξ t X ≤ value M Ω ξ t := by
  rw [value_eq]
  exact le_ciSup ⟨_, Set.forall_mem_range.mpr (direct_bound M Ω ξ ht)⟩ X

theorem reciprocal_le (ht : 0 < t) (Y : DualTest M) :
    reciprocal M Ω ξ t Y ≤ complement M Ω ξ t :=
  le_ciSup ⟨_, Set.forall_mem_range.mpr (reciprocal_bound M Ω ξ ht)⟩ Y

end UniqueCFT.Entropy.Pressure.Approximation
end
