module

public import StressTensor.Charge.Window.Strain
public import StressTensor.Charge.Polar
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge.Definition

/-! A single smooth radial cutoff serves all spectator points outside the
ball of radius two. The coefficient of its strain is supported on the
closed annulus and has the exact signed radial mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
open StressTensor.Charge.Window
open scoped Topology ContDiff

private def annulus : Set (Point 2) :=
  (fun u : Point 2 => radius u ^ 2) ⁻¹' Set.Icc (1 : ℝ) 4

private theorem annulus_compact : IsCompact annulus := by
  refine (isCompact_closedBall (0 : Point 2) 2).of_isClosed_subset
    (isClosed_Icc.preimage radius_square_smooth.continuous) ?_
  intro u hu
  have h : radius u ^ 2 ≤ 4 := hu.2
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  have hi := (coord_square u i).trans h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

private theorem annulus_bounds (u : Point 2) (hu : u ∈ annulus) :
    u ≠ 0 ∧ radius u ≤ 2 := by
  have hi : 1 ≤ radius u ^ 2 := hu.1
  have ho : radius u ^ 2 ≤ 4 := hu.2
  refine ⟨?_, by nlinarith⟩
  rintro rfl
  norm_num [radius] at hi

variable {χ : ℝ → ℝ} {f : RealTest}

private theorem derivative_outside (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1)
    (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) (u : Point 2) (hu : u ∉ annulus) :
    deriv χ (radius u ^ 2) = 0 := by
  simp only [annulus, Set.mem_preimage, Set.mem_Icc, not_and_or, not_le] at hu
  rcases hu with h | h
  · have hh : |radius u ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg _)]
    have he : χ =ᶠ[𝓝 (radius u ^ 2)] fun _ => 1 :=
      ((continuous_abs.tendsto _).eventually_lt_const hh).mono fun r hr => hi r hr.le
    rw [he.deriv_eq, deriv_const']
  · have he : χ =ᶠ[𝓝 (radius u ^ 2)] fun _ => 0 :=
      ((continuous_abs.tendsto _).eventually_const_lt (h.trans_le (le_abs_self _))).mono
        fun r hr => ho r hr.le
    rw [he.deriv_eq, deriv_const']

private theorem radial_strain (hs : ContDiff ℝ ∞ χ)
    (hf : (f : Point 2 → ℝ) = fun u => χ (radius u ^ 2)) (u : Point 2) :
    strainWindow f 0 u = Charge.shell χ u := by
  ext i j
  simp only [strainWindow, Matrix.of_apply, Pi.zero_apply, sub_zero,
    StressTensor.Ward.partial_apply, hf, radial_partial hs, Charge.shell, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private theorem radial_cutoff (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1)
    (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0)
    (hf : (f : Point 2 → ℝ) = fun u => χ (radius u ^ 2))
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (y : Point 2) (hy : 2 < radius y) :
    IsCutoff (m := 0) f 0 ![y] Fin.elim0 := by
  refine ⟨hc, ?_, ?_, fun j => j.elim0⟩
  · have h : radius 0 ^ 2 < 1 := by simp [radius]
    rw [hf]
    filter_upwards [(radius_square_smooth.continuous.tendsto 0).eventually_lt_const h] with u hu
    exact hi _ (by rw [abs_of_nonneg (sq_nonneg _)]; exact hu.le)
  · intro i
    fin_cases i
    have h : 4 < radius y ^ 2 := by nlinarith
    rw [hf]
    filter_upwards [(radius_square_smooth.continuous.tendsto y).eventually_const_lt h] with u hu
    exact ho _ (hu.le.trans (le_abs_self _))

/-- The same test and the same annulus work for every exterior spectator. -/
theorem window_exists :
    ∃ (χ : ℝ → ℝ) (f : RealTest) (S : Set (Point 2)),
      IsCompact S ∧ (∀ u ∈ S, u ≠ 0 ∧ radius u ≤ 2) ∧
      Continuous (fun u : Point 2 => deriv χ (radius u ^ 2)) ∧
      (∀ u ∉ S, deriv χ (radius u ^ 2) = 0) ∧
      (∀ u, strainWindow f 0 u = Charge.shell χ u) ∧
      (∀ y : Point 2, 2 < radius y → IsCutoff (m := 0) f 0 ![y] Fin.elim0) ∧
      (∫ u : Point 2, 2 * deriv χ (radius u ^ 2) / radius u) = -(4 * Real.pi) := by
  obtain ⟨χ, hs, hi, ho⟩ := cutoff_exists
  have hc : HasCompactSupport (fun u : Point 2 => χ (radius u ^ 2)) := by
    have h := cutoff_compact ho zero_lt_one
    unfold cutoff at h
    simpa only [inv_one, one_smul] using h
  let f : RealTest := hc.toSchwartzMap (hs.comp radius_square_smooth)
  have hf : (f : Point 2 → ℝ) = fun u => χ (radius u ^ 2) := rfl
  exact ⟨χ, f, annulus, annulus_compact, annulus_bounds,
    (hs.continuous_deriv (by simp)).comp radius_square_smooth.continuous,
    derivative_outside hi ho, radial_strain hs hf, radial_cutoff hi ho hf hc, Charge.polar hs hi ho⟩

end StressTensor.IsingIII.TTT.Ward
end
