module

public import UniqueCFT.Analysis.Modular.Borchers.Orbit
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Entire modular evolutions with low spectral cutoffs

Each cutoff factors through an existing Gaussian-smoothed vector.
The reflected adjoint is entire as an operator-valued map.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Borchers
open scoped ComplexConjugate Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem low_adjoint (n : ℕ) : star (low S n) = low S n :=
  (cfc_star (middle n) _).symm

theorem low_contract (n : ℕ) (x : E) : ‖low S n x‖ ≤ ‖x‖ := by
  have he : ‖low S n‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro s _
    rw [Real.norm_eq_abs, abs_of_nonneg (middle_mem n s).1]
    exact (middle_mem n s).2
  exact ((low S n).le_of_opNorm_le he x).trans_eq (one_mul _)

theorem low_zero_factor (n : ℕ) :
    ∃ G : E →L[ℂ] E, low S n = zeroOperator S * G := by
  obtain ⟨B, hB⟩ := low_factor S continuous_zeroWave
    (fun _ hs ht => (zeroWave_pos hs ht).ne') n
  have he := congrArg star hB
  change star (low S n) = star (B * zeroOperator S) at he
  rw [low_adjoint, star_mul, (zeroOperator_selfAdjoint S).star_eq] at he
  exact ⟨_, he⟩

def factor (n : ℕ) := (low_zero_factor S n).choose

def smooth (n : ℕ) (z : ℂ) : E →L[ℂ] E :=
  lift S (waveMap (-z * I / (2 * π))) * factor S n

theorem smooth_apply (n : ℕ) (z : ℂ) (x : E) :
    smooth S n z x = Borchers.orbit S z (factor S n x) := rfl

theorem smooth_differentiable (n : ℕ) : Differentiable ℂ (smooth S n) := by
  have hd := ((liftLinear S).differentiable.comp differentiable_waveMap).comp
    (show Differentiable ℂ (fun z : ℂ => -z * I / (2 * π)) by fun_prop)
  exact hd.mul_const (factor S n)

theorem smooth_adjoint (n : ℕ) :
    Differentiable ℂ (fun z => star (smooth S n (-conj z))) := by
  intro z
  apply (differentiableAt_star_conj_iff (f := smooth S n ∘ Neg.neg)).mpr
  exact ((smooth_differentiable S n).comp differentiable_neg) _

theorem smooth_real (n : ℕ) (t : ℝ) (x : E) :
    smooth S n t x = motion S t (low S n x) := by
  rw [smooth_apply, orbit_base, (low_zero_factor S n).choose_spec]
  rfl

theorem smooth_graph (n : ℕ) (t : ℝ) (x : E) :
    Graph S (smooth S n t x) (polar S (smooth S n (t + π * I) x)) :=
  orbit_graph S t _

theorem smooth_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip, ‖smooth S n z‖ ≤ C := by
  have hc := (smooth_differentiable S n).continuous.comp
    (continuous_ofReal.mul (continuous_const (y := I)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl,Real.pi_pos.le⟩), fun z hz => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0 ⟨le_rfl,Real.pi_pos.le⟩))
  intro x
  have he := orbit_add S z.re (z.im * I) (factor S n x)
  rw [add_comm, re_add_im] at he
  rw [smooth_apply, he, (motion S _).norm_map]
  exact (smooth S n (z.im*I)).le_of_opNorm_le (hC z.im hz) x

end UniqueCFT.Modular.Inclusion
end
