module

public import UniqueCFT.Entropy.Pressure.Approximation.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for normalized vector states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open PulseWord.Algebra
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) {Ω ξ : H} {t : ℝ}

theorem value_upper (Ω : H) (hx : ‖ξ‖ = 1) (ht : 0 < t) :
    value M Ω ξ t ≤ 1 / t := by
  rw [value_eq]
  exact ciSup_le fun X => by simpa only [hx, one_pow] using direct_bound M Ω ξ ht X

theorem integrand_nonneg (hu : ‖Ω‖ = 1) (hx : ‖ξ‖ = 1) (ht : 0 < t) :
    0 ≤ Kosaki.integrand (value M Ω ξ) t := by
  let c : ℝ := 1/(1+t)
  have hc : 0 < c := by unfold c; positivity
  let X : M := ⟨(c : ℂ) • (1 : H →L[ℂ] H), M.toStarSubalgebra.smul_mem (one_mem _) _⟩
  refine sub_nonneg.mpr (le_trans (le_of_eq ?_) (direct_le M Ω ξ ht X))
  change c = sample ξ (((c : ℂ) • (1 : H →L[ℂ] H)) ξ)
    (star ((c : ℂ) • (1 : H →L[ℂ] H)) Ω) t
  simp only [sample, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
    smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx, hu, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, mul_one]
  simp [sq]
  unfold c
  field_simp
  ring

end UniqueCFT.Entropy.Pressure.Approximation
end
