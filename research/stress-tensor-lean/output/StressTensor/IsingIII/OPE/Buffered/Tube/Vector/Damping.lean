module

public import OSReconstruction.SCV.PaleyWienerSchwartz

/-! A single Schwartz approximation for all matrix elements of a spectral
distribution. The cutoff restricts the negative part of the damping exponent. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter
open scoped Topology

/-- The damped tests converge in the Schwartz topology to a test agreeing
with the input on the full dual cone. -/
theorem exists_damping {m : ℕ} (C : Set (Fin m → ℝ)) (η : Fin m → ℝ) (hη : η ∈ C)
    (f : SchwartzMap (Fin m → ℝ) ℂ) :
    ∃ (g : SchwartzMap (Fin m → ℝ) ℂ) (Φ : ℝ → SchwartzMap (Fin m → ℝ) ℂ),
      (∀ ξ ∈ DualConeFlat C, g ξ = f ξ) ∧
      (∀ ε > 0, ∀ ξ, Φ ε ξ = Complex.exp (-(ε : ℂ) * (etaPairingCLM η ξ : ℂ)) *
        (((dualConeCutoff C).val ξ : ℂ) * f ξ)) ∧ Tendsto Φ (𝓝[>] 0) (𝓝 g) := by
  let g := SchwartzMap.smulLeftCLM ℂ (fun ξ => ((dualConeCutoff C).val ξ : ℂ)) f
  have hg (ξ) : g ξ = ((dualConeCutoff C).val ξ : ℂ) * f ξ := by
    exact SchwartzMap.smulLeftCLM_apply_apply
      (dualConeCutoff_hasTemperateGrowthComplex (C := C)) f ξ
  let L := etaPairingCLM η
  have hsupp : ∃ M : ℝ, ∀ ξ ∈ Function.support (⇑g), -M ≤ L ξ := by
    refine ⟨‖L‖ * 2, fun ξ hξ => ?_⟩
    have hd : Metric.infDist ξ (DualConeFlat C) < 2 := by
      by_contra! hd
      apply Function.mem_support.mp hξ
      rw [hg, (dualConeCutoff C).support_bound ξ (by linarith)]
      simp
    obtain ⟨p, hp, hdist⟩ :=
      (Metric.infDist_lt_iff (show (DualConeFlat C).Nonempty from ⟨0, zero_mem_dualConeFlat C⟩)).mp hd
    have hpos : 0 ≤ L p := by
      change 0 ≤ etaPairingCLM η p
      rw [etaPairingCLM_apply]
      exact (mem_dualConeFlat.mp hp) η hη
    have hbound : ‖L (ξ - p)‖ ≤ ‖L‖ * 2 :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact hdist.le) (norm_nonneg _))
    rw [Real.norm_eq_abs, map_sub] at hbound
    linarith [(abs_le.mp hbound).1]
  obtain ⟨Φ, hΦ, hlim⟩ := schwartz_exp_damping_tendsto g L hsupp
  refine ⟨g, Φ, ?_, ?_, hlim⟩
  · intro ξ hξ
    rw [hg, fixedConeCutoff_eq_one_on_dualCone _ hξ]
    simp
  · intro ε hε ξ
    rw [hΦ ε hε, hg]

end StressTensor.IsingIII.OPE.Buffered.Tube
