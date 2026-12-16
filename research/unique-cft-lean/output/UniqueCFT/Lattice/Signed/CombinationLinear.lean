module

public import UniqueCFT.Lattice.Signed.Sinh
import UniqueCFT.Lattice.Even.Cosine
import Mathlib.Tactic.Ring

/-!
# Covariances of finite magnetic expansions

Linearity uses only continuity on the compact spin configuration space.
In particular the supports of the probes need not be disjoint.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory QFTModel.Ising3D

variable {k l : ℕ} (ν : CriticalState) (p : NormalizationTest)

/-- A finite combination evaluated at one lattice scale. -/
def sinhSum (n : ℕ) (f : Fin k → RealTest) (c : Fin k → ℝ) (σ : SpinConfiguration) :=
  ∑ i, c i * sinhReading ν p n (f i) σ

theorem combination_continuous {n : ℕ} (hn : 0 < n) (f : RealTest) :
    Continuous (sinhReading ν p n f) :=
  Real.continuous_sinh.comp ((continuous_eval_const f).comp
    (Sampling.normalized_continuous ν p (by positivity : 0 < (n : ℝ)⁻¹)))

theorem sinhSum_continuous {n : ℕ} (hn : 0 < n) (f : Fin k → RealTest) (c : Fin k → ℝ) :
    Continuous (sinhSum ν p n f c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (combination_continuous ν p hn (f i))

theorem spinCov_sinhSum_left {n : ℕ} (hn : 0 < n) (f : Fin k → RealTest) (c : Fin k → ℝ)
    {H : SpinConfiguration → ℝ} (hh : Continuous H) :
    spinCov ν (sinhSum ν p n f c) H = ∑ i, c i * spinCov ν (sinhReading ν p n (f i)) H := by
  have hi (i : Fin k) : Continuous (fun σ => c i * sinhReading ν p n (f i) σ) :=
    continuous_const.mul (combination_continuous ν p hn _)
  have hj (i : Fin k) : Continuous (fun σ => c i * sinhReading ν p n (f i) σ * H σ) :=
    (hi i).mul hh
  simp only [spinCov, sinhSum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (hj i).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_finsetSum _ (fun i _ => (hi i).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, integral_const_mul, mul_sub]

private theorem combination_comm (F H : SpinConfiguration → ℝ) : spinCov ν H F = spinCov ν F H := by
  simp only [spinCov, mul_comm (∫ σ, H σ ∂ν.val.toMeasure), mul_comm (H _)]

theorem spinCov_sinhSum_right {n : ℕ} (hn : 0 < n) (f : Fin k → RealTest) (c : Fin k → ℝ)
    {H : SpinConfiguration → ℝ} (hh : Continuous H) :
    spinCov ν H (sinhSum ν p n f c) = ∑ i, c i * spinCov ν H (sinhReading ν p n (f i)) := by
  rw [combination_comm, spinCov_sinhSum_left ν p hn f c hh]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (combination_comm ν _ _)

theorem spinCov_sinhSum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : Fin k → RealTest)
    (g : Fin l → RealTest) (c : Fin k → ℝ) (d : Fin l → ℝ) :
    spinCov ν (sinhSum ν p n f c) (sinhSum ν p m g d) =
      ∑ i, ∑ j, c i * d j * spinCov ν (sinhReading ν p n (f i)) (sinhReading ν p m (g j)) := by
  rw [spinCov_sinhSum_left ν p hn f c (sinhSum_continuous ν p hm g d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spinCov_sinhSum_right ν p hm g d (combination_continuous ν p hn (f i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end UniqueCFT.Mixing

end
