module

public import UniqueCFT.Lattice.ExternalField.LocalScreening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Screening on a fixed five-to-one observation window

The two grids have the same observation length in lattice units.
Only the model directions in the outer cube and the input directions
seen by them require dose bounds. The lower dose is needed exclusively
on the even sites in the central part of the annulus.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Gibbs Overlap MeasureTheory
open scoped RealInnerProductSpace

/-- Geometric and dose conditions at a single window, in the original
observation coordinates before erasing any fields. -/
structure WindowBand {D U : Finset Site} {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : CriticalState) (o : Site) (d : ℕ) (ℓ t : ℝ)
    (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) (u : ↥U → E) : Prop where
  model : SpatialCells L v
  input : SpatialCells L u
  forward : ∀ z : ℝ, 1 ≤ z → SpatialRange L v u z (24 * (1 + z * (ℓ / ℓ)))
  reverse : ∀ z : ℝ, 1 ≤ z → SpatialRange L u v z (24 * (1 + z * (ℓ / ℓ)))
  upper : ∀ i : ↥D, latticeRadius (i.val - o) ≤ 5 * d → varianceScale ν ℓ * ‖v i‖ ^ 2 ≤ 2048 * t
  upper_input : ∀ i : ↥D, latticeRadius (i.val - o) ≤ 5 * d → ∀ j : ↥U, ⟪v i, u j⟫ ≠ 0 →
    varianceScale ν ℓ * ‖u j‖ ^ 2 ≤ 2048 * t
  lower : ∀ i ∈ reportSet D o d (5 * d) d, t / 32 ≤ varianceScale ν ℓ * ‖v i‖ ^ 2

/-- A screening estimate uniform in position, observation space, grid,
and pair of spatial profiles. -/
theorem exists_window_band_decay (ν : CriticalState) {t N : ℝ} (ht : 0 < t) (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D U : Finset Site) (o : Site) (d : ℕ) (ℓ M : ℝ),
      (n : ℝ) ≤ ℓ → ℓ ≤ d → 0 < M → M * ℓ ≤ 128 * d → translate o (box (5 * d)) ⊆ D →
    ∀ {X E : Type} [MeasurableSpace X] {μ : Measure X}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      [FiniteDimensional ℝ E] {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E} {u : ↥U → E},
      WindowBand ν o d ℓ t L v u →
      (∫ g, bandCost D o d (5 * d) g ∂arrayFieldLaw v u) ≤ C * M ^ (-N) := by
  obtain ⟨n, C, hn, hC, h⟩ := exists_local_band_decay ν 5 (by decide)
    (M := 24) (c := t / 32) (A := 2048 * t) (A' := 2048 * t)
    (by norm_num) (by positivity) (by positivity) (by positivity) hN
  refine ⟨n, C * (128 : ℝ) ^ N, hn, by positivity, ?_⟩
  intro D U o d ℓ M hl hd hM hm hD X E _ μ _ _ _ _ _ L v u hw
  have hℓ := (Nat.cast_pos.mpr hn).trans_le hl
  have hu := h D U o d (5 * d) d ℓ ℓ hl hl (Nat.cast_le.mp (hl.trans hd))
    (by omega) le_rfl hD v u hw.model hw.input hw.forward hw.reverse
    hw.upper hw.upper_input hw.lower
  have hratio : M / 128 ≤ ((5 * d : ℕ) : ℝ) / ℓ := by
    rw [div_le_div_iff₀ (by norm_num) hℓ, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm, Nat.cast_nonneg (α := ℝ) d]
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hratio (neg_nonpos.mpr hN)) hC.le).trans_eq ?_)
  rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128),
    div_inv_eq_mul]
  ring

end UniqueCFT.Mixing
end
