module

public import UniqueCFT.Analysis.Modular.Gaussian.Wave
public import UniqueCFT.Analysis.Modular.ComplexCalculus
public import UniqueCFT.Analysis.Modular.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Imaginary shifts of Gaussian wave multipliers

On each bounded spectral window the phase of the unitary group is the
imaginary translation of the Gaussian parameter. Strong convergence of
the windows then gives this identity on the entire Hilbert space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Filter
open scoped Real Topology

theorem frequency_of_middle {n : ℕ} {s : ℝ} (hs : middle n s ≠ 0) :
    frequency n s = -logRatio s / (2 * π) := by
  obtain ⟨h₁, h₂⟩ := middle_support hs
  have hp := threshold_pos n
  have e₁ : clip n s = s := by rw [clip, min_eq_left (by linarith), max_eq_right h₁.le]
  have e₂ : clip n (1-s) = 1-s := by rw [clip, min_eq_left (by linarith), max_eq_right h₂.le]
  rw [frequency, e₁, e₂, logRatio, Real.log_div (hp.trans h₂).ne' (hp.trans h₁).ne',
    neg_sub]

def middleMap (n : ℕ) : C(Axis, ℂ) :=
  ⟨fun s => (middle n s.val : ℂ), continuous_ofReal.comp
    ((middle_continuous n).comp continuous_subtypeVal)⟩

def frequencyMap (n : ℕ) : C(Axis, ℂ) :=
  ⟨fun s => (frequency n s.val : ℂ), continuous_ofReal.comp
    ((frequency_continuous n).comp continuous_subtypeVal)⟩

def phaseMap (n : ℕ) (t : ℝ) : C(Axis, ℂ) :=
  NormedSpace.exp ((t : ℂ) • I • frequencyMap n)

theorem phaseMap_apply (n : ℕ) (t : ℝ) (s : Axis) :
    phaseMap n t s = Complex.exp (t * (I * frequency n s.val)) := by
  let +nondep : NormedAlgebra ℚ C(Axis, ℂ) := .restrictScalars ℚ ℂ _
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ s)
    (ContinuousMap.evalCLM ℂ (M := ℂ) s).continuous ((t : ℂ) • I • frequencyMap n)

theorem phaseMap_mul_wave (n : ℕ) (t : ℝ) (z : ℂ) :
    phaseMap n t * (middleMap n * waveMap z) =
      middleMap n * waveMap (z + (-(t : ℂ) * I / (2 * π))) := by
  ext s
  simp only [ContinuousMap.mul_apply, phaseMap_apply, waveMap_apply]
  change _ * ((middle n s.val : ℂ) * _) = (middle n s.val : ℂ) * _
  by_cases hs : middle n s.val = 0
  · simp [hs]
  rw [frequency_of_middle hs, mul_left_comm]
  apply congrArg ((middle n s.val : ℂ) * ·)
  rw [wave, wave, mul_left_comm, Contour.phi, Contour.phi, ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem lift_middle (n : ℕ) : lift S (middleMap n) = low S n :=
  lift_real S (middle_continuous n).continuousOn fun _ => rfl

theorem lift_frequency (n : ℕ) : lift S (frequencyMap n) = generator S n :=
  lift_real S (frequency_continuous n).continuousOn fun _ => rfl

theorem lift_phase (n : ℕ) (t : ℝ) : lift S (phaseMap n t) = approx S n t := by
  let +nondep : NormedAlgebra ℚ C(Axis, ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [phaseMap, NormedSpace.map_exp (lift S) (continuous_lift S), map_smul, map_smul,
    lift_frequency, Complex.coe_smul]
  rfl

theorem motion_wave_shift (t : ℝ) (z : ℂ) (x : E) :
    motion S t (lift S (waveMap z) x) =
      lift S (waveMap (z + (-(t : ℂ) * I / (2 * π)))) x := by
  refine tendsto_nhds_unique
    (((motion S t).continuous.tendsto _).comp (low_tendsto S (lift S (waveMap z) x)))
    ((low_tendsto S _).congr fun n => ?_)
  have he := congrArg (lift S) (phaseMap_mul_wave n t z)
  simp only [map_mul, lift_phase, lift_middle] at he
  simp only [Function.comp_apply, motion_low]
  exact DFunLike.congr_fun he.symm x

theorem motion_wave (t : ℝ) (x : E) :
    motion S t (lift S (waveMap 0) x) =
      lift S (waveMap (-(t : ℂ) * I / (2 * π))) x := by
  simpa only [zero_add] using motion_wave_shift S t 0 x

end UniqueCFT.Modular
end
