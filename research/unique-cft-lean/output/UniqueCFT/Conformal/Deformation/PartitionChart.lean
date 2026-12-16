module

public import UniqueCFT.Conformal.Deformation.PartitionFull
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single refined layer covers a local chart, including its closed
boundary. Its natural mesh is the physical chart width divided by the
refinement factor k. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {k t : ℕ}

theorem M_pos : 0 < G.M := by exact_mod_cast G.width ▸ s.M_pos

def chartScale (c : G.CellIndex) : ℝ := 2 * s.M * G.chartWidth c

theorem chartScale_pos (c : G.CellIndex) : 0 < G.chartScale c :=
  mul_pos (mul_pos zero_lt_two s.M_pos) (G.chartWidth_pos c)

abbrev chartSize (k : ℕ) := layerSize (2 * k * G.M) 0

abbrev chartStage (k : ℕ) (c : G.CellIndex) :=
  stage (2 * k * G.M) 0 (G.chartScale c) (G.centerAt c)

theorem chartSize_le (k : ℕ) : (G.chartSize k : ℝ) ≤ refinementCount k * s.M ^ 3 := by
  refine (layer_count (2 * k * G.M) 0).trans_eq ?_
  rw [G.width, refinementCount]
  push_cast
  ring

theorem chartStage_width (hk : 0 < k) (c : G.CellIndex) :
    G.chartScale c * Tiling.width (2 * k * G.M) 0 = G.chartWidth c / k := by
  have hm := s.M_pos
  rw [chartScale, Tiling.width, Nat.zero_sub, pow_zero, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, ← G.width]
  field_simp

theorem chartStage_end (hk : 8 ≤ k) (c : G.CellIndex)
    {x : Point 2} (hx : x ∈ G.chartWindow c) :
    G.chartStage k c (G.chartSize k) x = 1 := by
  have hw := G.chartScale_pos c
  have hd : ‖x - G.centerAt c‖ ≤ G.chartScale c / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : |x i - G.centerAt c i| ≤ G.M * G.chartWidth c := hx i
    rw [← G.width] at hi
    rw [Pi.sub_apply, Real.norm_eq_abs, chartScale]
    linarith
  have hn : ‖(G.chartScale c)⁻¹ • (x - G.centerAt c)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_le_iff₀ hw]
    linarith
  have he : (G.chartScale c)⁻¹ • (x - G.centerAt c) ∈ cube (2 ^ 0) := by
    intro i
    have hi := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hn i
    rw [Real.norm_eq_abs] at hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi
    rw [pow_zero]
    exact ⟨by linarith, by linarith⟩
  have hN := Nat.mul_pos (show 0 < 2 * k by omega) G.M_pos
  simpa only [patchOffset, zero_add, Finset.sum_range_one] using stage_end hN he

theorem chartWidth_le_ratio (c : G.CellIndex) : G.chartWidth c ≤ s.L / s.N := by
  rw [chartWidth, width_eq_scale G.mesh]
  exact div_le_div_of_nonneg_right (G.layer_le (mem_grid.mp c.property).1) s.N_pos.le

theorem chartStage_small (hk : 8 ≤ k) (c : G.CellIndex)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k) :
    40000 * overlapBound * ((2 * k * G.M : ℕ) * G.chartScale c * patchRadius 0 * s.h) < 1 := by
  apply refinement_small (by omega : 0 < k) hs
  rw [chartScale, patchRadius, Nat.zero_sub, pow_zero, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    ← G.width]
  have hh := s.hh
  have he := mul_le_mul_of_nonneg_left (G.chartWidth_le_ratio c)
    (show 0 ≤ 4 * k * s.M ^ 2 * s.h by positivity)
  calc
    _ = 4 * k * s.M ^ 2 * s.h * G.chartWidth c := by ring
    _ ≤ _ := he
    _ = _ := by ring

theorem chartStage_cost (hk : 8 ≤ k) (c : G.CellIndex) (a b : Point 2) :
    patchCost (3 * G.chartScale c) (G.chartWidth c / k) overlapBound a b ≤
      refinementCost k * (s.M ^ 2 *
        QuantumFieldTheory.radius (G.chartWidth c • a - G.chartWidth c • b)) := by
  have hr := G.chartWidth_pos c
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he := norm_le_euclidean_radius (G.chartWidth c • a - G.chartWidth c • b)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_sub] at he
  have hB := zero_lt_one.trans_le overlapBound_ge_one
  calc
    _ = refinementCost k * (s.M ^ 2 * (G.chartWidth c * ‖a - b‖)) := by
      unfold patchCost chartScale refinementCost
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      (refinementCost_pos (by omega)).le

namespace ChartBounds

variable {G} (hg : G.ChartBounds)

include hg in
theorem chartParameter_norm (c : G.CellIndex) (j : Fin 5) :
    ‖G.chartParameter c j‖ ≤ 2 * s.h := by
  have hh := s.hh
  refine (norm_le_euclidean_radius _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [radius_sq]
  exact hg.chartParameter_sq c j

include hg in
theorem chartStage_step (hk : 8 ≤ k)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (c : G.CellIndex) (a b : Fin 5) (ht : t < G.chartSize k) :
    ∃ q ∈ grid (2 * k * G.M) 0, q.1 = 0 ∧
      PatchStep (3 * G.chartScale c) (G.chartWidth c / k) overlapBound (G.centerAt c)
        (G.chartParameter c a) (G.chartParameter c b)
        (G.centerAt c + G.chartScale c • patchCenter (2 * k * G.M) q)
        (G.chartStage k c t) (G.chartStage k c (t + 1)) := by
  have hN := (show 8 ≤ 2 * k by omega).trans (Nat.le_mul_of_pos_right _ G.M_pos)
  have hh := stage_step_of_small hN (G.chartScale_pos c) s.hh.le (G.centerAt c)
    (le_refl 0) ht (hg.chartParameter_norm c a) (hg.chartParameter_norm c b)
    (G.chartStage_small hk c hs)
  rw [G.chartStage_width (by omega)] at hh
  simpa only [patchRadius, Nat.zero_sub, pow_zero, mul_one, patchOffset, Finset.range_zero,
    Finset.sum_empty, zero_add] using hh

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
