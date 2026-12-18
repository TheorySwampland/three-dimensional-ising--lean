module

public import StressTensor.Affine.Grid
public import StressTensor.Ward.Probe
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! Sampling a smooth real magnetic test in the whitened coordinates of
the finite physical observation. The domain uses the same sup norm as
the physical support condition. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

/-- The coefficient of a test in a normalized site indicator. -/
def sample (s M : ℕ) (φ : RealTest) : Affine.Space (Affine.domain s M) :=
  WithLp.toLp 2 fun i : ↥(Affine.domain s M) =>
    (Real.sqrt ((s:ℝ)^3))⁻¹ * φ (latticePoint (s:ℝ)⁻¹ i.val)

theorem sample_apply (s M : ℕ) (φ : RealTest) (i : ↥(Affine.domain s M)) :
    sample s M φ i = (Real.sqrt ((s:ℝ)^3))⁻¹ * φ (latticePoint (s:ℝ)⁻¹ i.val) := rfl

theorem mesh : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (𝓝[>] 0) := by
  exact tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

variable {φ : RealTest} {s M : ℕ}

theorem outside (hs : 0 < s)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (i : Site)
    (hi : i ∉ Affine.domain s M) : φ (latticePoint (s:ℝ)⁻¹ i) = 0 := by
  by_contra h
  have hlt : ‖latticePoint (s:ℝ)⁻¹ i‖ < (M:ℝ) := hφ (subset_tsupport _ h)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [UniqueCFT.Fusion.scaled_norm (inv_pos.mpr hs'), inv_mul_lt_iff₀ hs'] at hlt
  exact hi (mem_box_iff_latticeRadius_le.mpr (Nat.le_floor hlt.le))

theorem covered (hs : 0 < s)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Ward.Covers (Affine.domain s M) (s:ℝ)⁻¹ (fun _ : Fin 1 => φ) :=
  fun _ => outside hs hφ

theorem compact (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    HasCompactSupport (φ : Point 2 → ℝ) :=
  (isCompact_closedBall (0 : Point 2) M).of_isClosed_subset (isClosed_tsupport _)
    (fun _ hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hφ hx).le))

end StressTensor.Local.Fourier
end
