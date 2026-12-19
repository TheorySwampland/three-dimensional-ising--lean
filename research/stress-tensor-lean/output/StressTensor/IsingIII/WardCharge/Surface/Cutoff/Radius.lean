module

public import StressTensor.IsingIII.WardCharge.Surface.Basic
import UniqueCFT.Analysis.Newton
import UniqueCFT.Analysis.HarmonicProfile
import StressTensor.Ward.Test

/-! A radial profile that is constant near zero yields a smooth test at
the center as well. Its Euclidean support is bounded in the coordinate
supremum norm used by the Schwartz space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- Convert a smooth radial profile into a compact test with exact
coordinate derivatives away from its center. -/
theorem radial_test (o : Point 2) {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hi : ∀ t ≤ a, f t = 1) (ho : ∀ t ≥ b, f t = 0) :
    ∃ χ : RealTest, HasCompactSupport (χ : Point 2 → ℝ) ∧
      (∀ u, χ u = f (radius (u - o))) ∧
      ∀ u : Point 2, u ≠ o → ∀ i : Fin 3,
        partialTest i χ u = deriv f (radius (u - o)) * ((u i - o i) / radius (u - o)) := by
  let ρ := fun u : Point 2 => radius (u - o)
  have hc : HasCompactSupport (f ∘ ρ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o b) ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (UniqueCFT.norm_le_euclidean_radius _).trans
      (le_of_not_gt fun h => hu (ho _ h.le))
  have hd : ContDiff ℝ ∞ (f ∘ ρ) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : u = o
    · subst u
      have hρ : Continuous ρ := by unfold ρ radius; fun_prop
      have h0 : ρ o < a := by simpa [ρ, radius] using ha
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hρ.tendsto o).eventually_lt_const h0] with u hu
      exact hi _ hu.le
    exact hs.comp_contDiffAt u (UniqueCFT.contDiffAt_radius_sub hu)
  refine ⟨hc.toSchwartzMap hd, hc, fun _ => rfl, ?_⟩
  intro u hu i
  rw [Ward.partial_apply]
  have h := ((hs.differentiable (by simp) (ρ u)).hasDerivAt).comp_hasFDerivAt u
    ((UniqueCFT.contDiffAt_radius_sub hu).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (f ∘ fun z => radius (z - o)) u (Pi.single i 1) = _
  rw [h.fderiv, smul_apply, smul_eq_mul, UniqueCFT.partial_radius_sub hu]

end StressTensor.IsingIII.WardCharge.Surface
end
