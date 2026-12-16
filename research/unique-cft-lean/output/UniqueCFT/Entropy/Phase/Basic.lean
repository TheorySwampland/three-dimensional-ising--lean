module

public import UniqueCFT.Entropy.WordSpectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Density powers in a finite spectral resolution

The time s equals 2π times the exponent of the imaginary power. At zero
weight the logarithm convention makes the phase one. All identities
below apply without a faithfulness assumption.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open scoped Real ComplexConjugate

def wave (s w : ℝ) : ℂ := Complex.exp (Complex.I * (s * Real.log w / (2*π) : ℝ))

theorem wave_add (s t w : ℝ) : wave (s+t) w = wave s w * wave t w := by
  unfold wave
  rw [add_mul, add_div, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem wave_zero (w : ℝ) : wave 0 w = 1 := by simp [wave]

theorem wave_star (s w : ℝ) : star (wave s w) = wave (-s) w := by
  rw [wave, wave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, neg_mul, neg_div, Complex.ofReal_neg, mul_neg]

theorem wave_continuous (w : ℝ) : Continuous (fun s => wave s w) := by
  unfold wave
  fun_prop

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} [Fintype ι] (R : Spectrum A ι) (Ω : H)

/-- The spectral expansion of ρ^(is/(2π)), extended to the full space. -/
def phase (s : ℝ) : H →L[ℂ] H :=
  ∑ i, wave s (R.weights Ω i) • (R.ray i).p

theorem phase_mem (s : ℝ) : R.phase Ω s ∈ A := by
  apply A.toStarSubalgebra.sum_mem
  exact fun i _ => A.toStarSubalgebra.smul_mem (R.ray i).mem _

theorem phase_right (s : ℝ) (i : ι) :
    R.phase Ω s * (R.ray i).p = wave s (R.weights Ω i) • (R.ray i).p := by
  classical
  rw [phase, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, Ray.idem]
  · intro j _ hji
    rw [smul_mul_assoc, R.orth j i hji, smul_zero]
  · simp

theorem phase_left (s : ℝ) (i : ι) :
    (R.ray i).p * R.phase Ω s = wave s (R.weights Ω i) • (R.ray i).p := by
  classical
  rw [phase, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, Ray.idem]
  · intro j _ hji
    rw [mul_smul_comm, R.orth i j hji.symm, smul_zero]
  · simp

theorem phase_add (s t : ℝ) : R.phase Ω (s+t) = R.phase Ω s * R.phase Ω t := by
  conv_rhs => rhs; rw [phase]
  conv_lhs => rw [phase]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, phase_right, wave_add, mul_comm, mul_smul]

@[simp] theorem phase_zero : R.phase Ω 0 = 1 := by simp [phase, R.total]

theorem phase_star (s : ℝ) : star (R.phase Ω s) = R.phase Ω (-s) := by
  simp only [phase, star_sum, star_smul, wave_star, Ray.self]

theorem phase_unitary (s : ℝ) : R.phase Ω s ∈ unitary (H →L[ℂ] H) := by
  change star (R.phase Ω s) * R.phase Ω s = 1 ∧ R.phase Ω s * star (R.phase Ω s) = 1
  rw [phase_star, ← phase_add, ← phase_add, neg_add_cancel,
    add_neg_cancel, phase_zero]
  exact ⟨rfl, rfl⟩

theorem phase_isometry (s : ℝ) : Isometry (R.phase Ω s) :=
  AddMonoidHomClass.isometry_of_norm _ (ContinuousLinearMap.norm_map_of_mem_unitary
    (R.phase_unitary Ω s))

theorem phase_continuous : Continuous (R.phase Ω) := by
  unfold phase
  exact continuous_finsetSum _ fun i _ => (wave_continuous _).smul continuous_const

variable {R Ω}

theorem Diagonal.phase_cycle (h : R.Diagonal Ω) (s : ℝ) {x : H →L[ℂ] H} (hx : x ∈ A) :
    expect Ω (R.phase Ω s * x) = expect Ω (x * R.phase Ω s) := by
  rw [phase, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h.cycle i hx]

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
