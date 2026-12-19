module

public import StressTensor.IsingIII.RealTime.Band.Power
public import UniqueCFT.Conformal.Spectrum.Direction

/-! Polynomial square summability characterizes the smooth domain.
The reverse inclusion uses the closed Stone graph, so regularity of
the sum is obtained from the bands themselves. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

theorem energy_sum {v : ℕ → E} (hv : ∀ n, v n ∈ U.generatorDomain) (s : Finset ℕ) :
    (∑ n ∈ s, v n) ∈ U.generatorDomain ∧
      energy U (∑ n ∈ s, v n) = ∑ n ∈ s, energy U (v n) := by
  apply energy_derivative_eq
  simp only [map_sum, Finset.smul_sum]
  exact HasDerivAt.fun_sum fun n _ => hasDerivAt_energy U (hv n)

theorem energy_summable (hU : PositiveSpectrum U) (hx : Summable (weight U 1 x)) :
    Summable (fun n => energy U (proj U n x)) := by
  apply (summable_iff fun n => energy_mem hU (proj_mem U n x)).mpr
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hx
  rw [weight, pow_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (energy_upper hU (proj_mem U n x)) 2

theorem generator_of_weight (hU : PositiveSpectrum U) (hx : Summable (weight U 1 x)) :
    x ∈ U.generatorDomain := by
  have hs (s : Finset ℕ) := energy_sum (fun n => (smooth hU (proj_mem U n x)).mem) s
  refine (closed_energy U (f := fun s : Finset ℕ => ∑ n ∈ s, proj U n x)
    (Eventually.of_forall fun s => (hs s).1) (hasSum_proj hU x)
    (y := ∑' n, energy U (proj U n x)) ?_).1
  exact (energy_summable hU hx).hasSum.congr fun s => (hs s).2.symm

theorem weight_mono (U : OneParameterUnitaryGroup E) {j k : ℕ} (hjk : j ≤ k)
    (x : E) (n : ℕ) : weight U j x n ≤ weight U k x n := by
  unfold weight
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hjk) (norm_nonneg _)) 2

theorem energy_weight (hU : PositiveSpectrum U) {k : ℕ}
    (hx : Summable (weight U (k+1) x)) : Summable (weight U k (energy U x)) := by
  have hm := generator_of_weight hU (Summable.of_nonneg_of_le (weight_nonneg U 1 x)
    (weight_mono U (Nat.succ_le_succ (Nat.zero_le k)) x) hx)
  refine Summable.of_nonneg_of_le (weight_nonneg U k (energy U x)) (fun n => ?_) hx
  rw [weight, proj_energy hm, weight, pow_succ _ k, mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (energy_upper hU (proj_mem U n x)) (by positivity)) 2

theorem contDiff_of_weight (hU : PositiveSpectrum U) {k : ℕ}
    (hx : Summable (weight U k x)) : ContDiff ℝ k (fun t => U.U t x) := by
  induction k generalizing x with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using U.continuous x
  | succ k ih =>
    have hm := generator_of_weight hU (Summable.of_nonneg_of_le (weight_nonneg U 1 x)
      (weight_mono U (Nat.succ_le_succ (Nat.zero_le k)) x) hx)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_energy_at U hm t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => U.U t x) = fun t => Complex.I • U.U t (energy U x)
      from funext fun t => (hasDerivAt_energy_at U hm t).deriv]
    exact (ih (energy_weight hU hx)).const_smul Complex.I

theorem smooth_iff (hU : PositiveSpectrum U) (x : E) :
    SmoothVector U x ↔ ∀ k : ℕ, Summable (weight U k x) :=
  ⟨fun hx => weight_summable hU hx,
    fun hx => contDiff_infty.mpr fun k => contDiff_of_weight hU (hx k)⟩

end StressTensor.IsingIII.RealTime.Band
end
