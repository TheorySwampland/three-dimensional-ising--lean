module

public import UniqueCFT.Conformal.Radial.PacketPower
public import UniqueCFT.Conformal.Radial.Functional
public import UniqueCFT.Conformal.Radial.BallMarkov
import Mathlib.Tactic.Positivity

/-! Normalize the support of each local insertion and project to
the unit sphere. This projection is independent of the grid length.
Its norm is bounded by the original local L² norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Rigidity.Quadrature

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

def normalizePacket (R : ℝ) (x : Ambient μ) : Space μ :=
  (sphere μ).orthogonalProjectionOnto (unplace hμ hs 0 R x)

theorem normalizePacket_norm (R : ℝ) (x : Ambient μ) :
    ‖normalizePacket hμ hs R x‖ ≤ ‖x‖ :=
  ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq
    ((unplace hμ hs 0 R).norm_map x)

theorem normalizePacket_decays {x : ℕ → Ambient μ}
    (hsum : Summable (fun m => (packetRadius m)^8 * ‖x m‖)) :
    Decays (fun m => normalizePacket hμ hs (packetRadius m) (x m)) := by
  unfold Decays
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun m =>
    mul_le_mul_of_nonneg_left (normalizePacket_norm hμ hs _ _) (by positivity)) hsum

namespace LocalFunctional

variable (h : LocalFunctional μ F ρ)

theorem normalize_read {x : Ambient μ} (hx : x ∈ localSpace μ (inside R))
    (hR : 0 < R) (hr : 0 < r) (hr' : r*R ≤ ρ) (c : Point) :
    h.value (place hμ hs c (r*R) (normalizePacket hμ hs R x).val) =
      h.value (place hμ hs c r x) := by
  have hu := unplace_inside hμ hs hR (c := 0) (x := x) (by simpa using hx)
  have he := h.project c (r*R) (mul_pos hr hR) hr' _
    (place_inside hμ hs c (mul_pos hr hR) hu)
  rw [place_projection hμ hs c (mul_pos hr hR)] at he
  rw [← show h.value (place hμ hs c (r*R) (unplace hμ hs 0 R x)) =
      h.value (place hμ hs c (r*R) (normalizePacket hμ hs R x).val) from he]
  have ht := place_comp hμ hs hr hR c 0 (unplace hμ hs 0 R x)
  rw [place_unplace,smul_zero,add_zero] at ht
  rw [ht]

theorem table_of_local (hρ : 0 < ρ) {x : ℕ → Ambient μ}
    (hx : ∀ m, x m ∈ localSpace μ (inside (packetRadius m)))
    (hsum : Summable (fun m => (packetRadius m)^8 * ‖x m‖)) :
    ∃ w : ℕ → Space μ, Decays w ∧ ∀ᶠ N : ℕ in atTop,
      h.table hμ hs N w = ∑ m ∈ Finset.range (Nat.sqrt N),
        ∑ i : Fin 3 → Fin N, h.value (place hμ hs (node i) ((N:ℝ)⁻¹) (x m)) := by
  let w := fun m => normalizePacket hμ hs (packetRadius m) (x m)
  refine ⟨w,normalizePacket_decays hμ hs hsum,?_⟩
  filter_upwards [packet_small hρ,eventually_gt_atTop (0:ℕ)] with N hs' hN
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun i _ => ?_
  have he : (N:ℝ)⁻¹ * packetRadius m = packetRadius m / N := by rw [div_eq_inv_mul]
  have hq : (N:ℝ)⁻¹ * packetRadius m ≤ ρ := he.trans_le (hs' m (Finset.mem_range.mp hm))
  have hu := h.normalize_read hμ hs (hx m) (packetRadius_pos m) (by positivity) hq (node i)
  rw [he] at hu
  exact hu

end LocalFunctional
end UniqueCFT.Radial
end
