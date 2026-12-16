module

public import UniqueCFT.Conformal.Deformation.PartitionCost
public import UniqueCFT.Conformal.ObservationBoundChartGeometry
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Global patch geometry for an aligned report. Refining each original
tile k times per coordinate separates the microscopic test scale from
the dimensionless support radius of a single change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {k i t : ℕ} {b c : Point 2}

/-- Number of refined cells at each global layer. -/
abbrev fullSize (k : ℕ) := layerSize (k * G.N)

/-- Global stage, including the constant initial cutoff. -/
abbrev fullStage (k : ℕ) := stage (k * G.N) G.K 1 0

theorem fullSize_le (k i : ℕ) :
    (G.fullSize k i : ℝ) ≤ refinementCount k * s.N ^ 3 := by
  refine (layer_count (k * G.N) i).trans ?_
  rw [G.mesh, Nat.cast_mul, mul_pow, refinementCount]
  linarith only [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3)
    (pow_nonneg (Nat.cast_nonneg G.N) 3)]

theorem fullStage_end (hk : 8 ≤ k) {x : Point 2} (hx : x ∈ cube (2 ^ G.K)) :
    G.fullStage k (patchOffset (G.fullSize k) (G.K + 1)) x = 1 :=
  stage_end (Nat.mul_pos (by omega : 0 < k) G.N_pos) (by simpa using hx)

theorem layer_le (hi : i ≤ G.K) : patchRadius i ≤ s.L := by
  rw [← G.radius]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : i - 1 ≤ G.K)

theorem fullStage_small (hk : 8 ≤ k) (hi : i ≤ G.K)
    (hs : s.N * s.L * s.h < refinementThreshold k) :
    40000 * overlapBound * ((k * G.N : ℕ) * (1 : ℝ) * patchRadius i * s.h) < 1 := by
  apply refinement_small (by omega : 0 < k) hs
  rw [Nat.cast_mul, ← G.mesh]
  have hn := s.N_pos
  have hh := s.hh
  have hl := s.L_pos
  have he := mul_le_mul_of_nonneg_left (G.layer_le hi)
    (show 0 ≤ k * s.N * s.h by positivity)
  linarith only [he, show 0 ≤ (k : ℝ) * s.N * s.L * s.h by positivity]

theorem fullStage_cost (hk : 8 ≤ k) (i : ℕ) (b c : Point 2) :
    patchCost (3 * patchRadius i) (Tiling.width (k * G.N) i) overlapBound b c ≤
      refinementCost k * (s.N * patchRadius i * QuantumFieldTheory.radius (b - c)) := by
  have he := stage_cost_eq (Nat.mul_pos (by omega : 0 < k) G.N_pos) zero_lt_one i b c
  rw [mul_one, one_mul, Nat.cast_mul, ← G.mesh, mul_one] at he
  rw [he, refinementCost]
  have hd := zero_lt_one.trans_le (patchRadius_ge_one i)
  have hn := s.N_pos
  have hB := zero_lt_one.trans_le overlapBound_ge_one
  have hr := norm_le_euclidean_radius (b - c)
  have h₀ : 0 ≤ QuantumFieldTheory.radius (b - c) := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hr
      (show 0 ≤ overlapBound * k * s.N * patchRadius i by positivity),
    show 0 ≤ overlapBound * k * s.N * patchRadius i * QuantumFieldTheory.radius (b - c) by positivity]

theorem fullStage_step (hk : 8 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hc : ‖c‖ ≤ 2 * s.h) (hi : i ≤ G.K) (ht : t < G.fullSize k i) :
    ∃ q ∈ grid (k * G.N) G.K, q.1 = i ∧
      PatchStep (3 * patchRadius i) (Tiling.width (k * G.N) i) overlapBound 0 b c
        (patchCenter (k * G.N) q)
        (G.fullStage k (patchOffset (G.fullSize k) i + t))
        (G.fullStage k (patchOffset (G.fullSize k) i + t + 1)) := by
  simpa only [mul_one, one_mul, one_smul, zero_add] using
    stage_step_of_small (hk.trans (Nat.le_mul_of_pos_right k G.N_pos)) zero_lt_one
      s.hh.le 0 hi ht hb hc (G.fullStage_small hk hi hs)

theorem timeParameter_bound (s : Scale) (j : Fin 3) :
    ‖timeParameter (signedStep s.h j)‖ ≤ 2 * s.h := by
  apply (norm_le_euclidean_radius _).trans
  have hh := s.hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq, timeParameter_sq]
  fin_cases j <;> simp [signedStep] <;> nlinarith [sq_nonneg s.h]

end UniqueCFT.Observation.Spin.AlignedGrid
end
