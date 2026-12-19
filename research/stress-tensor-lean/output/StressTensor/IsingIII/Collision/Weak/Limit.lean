module

public import StressTensor.IsingIII.Collision.Weak.Parts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local uniform convergence of kernels implies weak convergence of
each ordered derivative against compactly supported tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Weak

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

local notation "E" => Config 2 4

/-- The convergence and smoothness assumptions refer only to the test
support. No bound on derivatives of the varying kernels is required. -/
theorem tendsto {m : ℕ} (v : Fin m → E) {φ f : E → ℝ} {F : ℝ → E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ (F t) x)
    (hu : TendstoUniformlyOn F f (𝓝[>] 0) (tsupport φ)) :
    Tendsto (fun t => ∫ x, iteratedFDeriv ℝ m (F t) x v * φ x) (𝓝[>] 0)
      (𝓝 (∫ x, iteratedFDeriv ℝ m f x v * φ x)) := by
  let ψ (x : E) := iteratedFDeriv ℝ m φ x v
  have hs : tsupport ψ ⊆ tsupport φ := support_test v
  have hz {x} (hx : x ∉ tsupport φ) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hi : Integrable ψ volume :=
    (smooth_test v hφ).continuous.integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hs)
  obtain ⟨_, hj, he⟩ := parts v hφ hc hf
  have hlim : Tendsto (fun t => ∫ x, F t x * ψ x) (𝓝[>] 0) (𝓝 (∫ x, f x * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖ψ x‖ + ‖f x * ψ x‖)
      (hF.mono fun t ht => (parts v hφ hc ht).2.1.aestronglyMeasurable) ?_
      (hi.norm.add hj.norm) (Eventually.of_forall fun x => ?_)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with t ht
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · have hd := (ht x hx).le
        rw [dist_comm, dist_eq_norm_sub] at hd
        have hbound := (norm_le_norm_sub_add (F t x) (f x)).trans (add_le_add hd le_rfl)
        simpa only [norm_mul, add_mul, one_mul] using
          mul_le_mul_of_nonneg_right hbound (norm_nonneg (ψ x))
      · simp [hz hx]
    · by_cases hx : x ∈ tsupport φ
      · exact (hu.tendsto_at hx).mul_const _
      · simp only [hz hx, mul_zero]
        exact tendsto_const_nhds
  rw [he]
  refine (hlim.const_mul ((-1 : ℝ) ^ m)).congr' ?_
  exact hF.mono fun t ht => (parts v hφ hc ht).2.2.symm

end StressTensor.IsingIII.Collision.Weak
end
