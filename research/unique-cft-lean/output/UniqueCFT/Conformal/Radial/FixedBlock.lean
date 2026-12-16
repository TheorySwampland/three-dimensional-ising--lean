module

public import UniqueCFT.Conformal.Radial.FixedTable
public import UniqueCFT.Conformal.Radial.Weighted
import Mathlib.Tactic.Positivity

/-! The neutral coordinate is computed on the original magnetic
readings before the coarse rescaling. A fixed observed direction
cannot survive when this coordinate is zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Coupling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {b : ℕ} {x : F} {v : ℕ → Ambient μ}

theorem table_shell (hρ : 0 < ρ) (hp : h.Periodic hμ)
    (hv : ∀ i, v i ∈ localSpace μ (inside (packetRadius i))) :
    ∀ᶠ N : ℕ in atTop, h.table hμ hs N (fun i => shell hs (packetRadius i) (v i)) =
      h.block hμ hs N v := by
  filter_upwards [packet_small hρ,eventually_gt_atTop (0:ℕ)] with N hs' hN
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h.packet_centered hμ hs hp hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (N:ℝ)⁻¹ * packetRadius m = packetRadius m / N := by rw [div_eq_inv_mul]
  have hq : (N:ℝ)⁻¹ * packetRadius m ≤ ρ := he.trans_le (hs' m (Finset.mem_range.mp hm))
  have hu := h.normalize_read hμ hs (hv m) (packetRadius_pos m) (by positivity) hq
    (latticePoint (N:ℝ)⁻¹ i.val)
  rw [he,normalizePacket,unplace_apply,neg_zero,shiftLp_zero] at hu
  exact hu

variable [CompleteSpace F]

theorem fixed_block (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    (hv : ∀ i, v i ∈ localSpace μ (inside (packetRadius i)))
    (hdec : Summable (fun i => (packetRadius i)^8 * ‖v i‖))
    (h₀ : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      coordinate hcf.1 3 (packetRadius i) (v i)) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => x - h.block hμ hcf.1 (b^n) v) atTop (𝓝 0)) :
    x = 0 := by
  refine h.fixed_table hμ hcf hρ hp hb
    (w := fun i => shell hcf.1 (packetRadius i) (v i)) ?_ h₀ (ht.congr' ?_)
  · exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
      mul_le_mul_of_nonneg_left (shell_le hcf.1 _ _) (by positivity)) hdec
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually
    (h.table_shell hμ hcf.1 hρ hp hv)] with n he
  exact congrArg (x - ·) he.symm

end UniqueCFT.Radial.LocalFunctional
end
