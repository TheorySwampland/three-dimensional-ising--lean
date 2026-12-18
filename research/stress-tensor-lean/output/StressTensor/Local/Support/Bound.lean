module

public import StressTensor.Local.Grid.Lift
public import StressTensor.Affine.Norm.Interface
public import StressTensor.Affine.Partition.Velocity
import Mathlib.Tactic.Positivity

/-! The affine score on the whole physical cube, for any mask of the
true signal. Includes the true report and pure white noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {ν : CriticalState} {M : ℕ}

theorem bound (h : Affine.Norm.GlobalBound ν 27) (hM : 0 < M) (A : Tensor) :
    ∃ C > 0, ∀ᶠ s : ℕ in atTop, ∀ T : Finset ↥(Grid.Box s M),
      L2Bound (reportLaw (prior ν (Grid.Box s M))
        (fun ω => select T (signal (Grid.Box s M) (strength ν s) ω) 0))
        (Affine.score ν (Grid.Box s M) (strength ν s) (velocity A 0) 0) C := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound A
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  let K := C*(M:ℝ)^3*(6*B*M)
  refine ⟨1+K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with s hs hsp T
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hsp
  have hd (i : Site) (hi : i ∈ Grid.Box s M) : (latticeRadius (i-0):ℝ) ≤ (M:ℝ)*s := by
    rw [sub_zero, mul_comm]
    exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)).trans (Nat.floor_le (by positivity))
  have ha (i : Site) : strength ν s i ^ 2 ≤ 27 / varianceScale ν s := by
    rw [strength, UniqueCFT.Sharp.amplitude_sq ν hs']
    exact div_le_div_of_nonneg_right (by norm_num) (varianceScale_pos ν hs').le
  obtain ⟨hu,hu'⟩ := Partition.velocity_local hb hB hs'.le hm 0
  exact (hs _ hm 0 _ hd _ ha T _ (by positivity : 0 ≤ 6*B*M) _
    hu (fun i j _ _ => hu' i j)).mono (le_add_of_nonneg_left zero_le_one)

theorem true_bound (h : Affine.Norm.GlobalBound ν 27) (hM : 0 < M) (A : Tensor) :
    ∃ C > 0, ∀ᶠ s : ℕ in atTop,
      L2Bound (reportLaw (prior ν (Grid.Box s M)) (signal (Grid.Box s M) (strength ν s)))
        (Affine.score ν (Grid.Box s M) (strength ν s) (velocity A 0) 0) C := by
  obtain ⟨C,hC,h'⟩ := bound h hM A
  refine ⟨C,hC,?_⟩
  filter_upwards [h'] with s hs
  have he : (fun ω => select Finset.univ (signal (Grid.Box s M) (strength ν s) ω) 0) =
      signal (Grid.Box s M) (strength ν s) := by
    funext ω
    ext i
    simp
  simpa only [he] using hs Finset.univ

theorem empty_report (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) :
    reportLaw (prior ν D) (fun ω => select ∅ (signal D b ω) 0) = stdGaussian (Space D) := by
  have he (ω : State D) : select ∅ (signal D b ω) 0 = 0 := by ext i; simp
  have hd : (fun x => ENNReal.ofReal
      (Mixture.density (prior ν D) (fun ω => select ∅ (signal D b ω) 0) x)) =
      (1 : Space D → ENNReal) := by
    funext x
    simp only [Mixture.density, he, Gaussian.kernel_zero, mul_one, prior_total,
      ENNReal.ofReal_one, Pi.one_apply]
  rw [reportLaw, densityMeasure, hd, withDensity_one]

theorem gaussian_bound (h : Affine.Norm.GlobalBound ν 27) (hM : 0 < M) (A : Tensor) :
    ∃ C > 0, ∀ᶠ s : ℕ in atTop,
      L2Bound (stdGaussian (Space (Grid.Box s M)))
        (Affine.score ν (Grid.Box s M) (strength ν s) (velocity A 0) 0) C := by
  obtain ⟨C,hC,h'⟩ := bound h hM A
  refine ⟨C,hC,?_⟩
  filter_upwards [h'] with s hs
  rw [← empty_report ν (Grid.Box s M) (strength ν s)]
  exact hs ∅

end StressTensor.Local.Support
end
