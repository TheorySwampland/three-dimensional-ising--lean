module

public import UniqueCFT.Observation.CellCore
public import UniqueCFT.Observation.PriorityGrid

/-! Realization of the covariance estimates on the physical grid.
Moments refer to individual masked likelihoods, prior to averaging over
reveal orders. Spatial mixing is used only on nonfrozen cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

/-- The constants A, P and J bound the local contrasts, the linear test
and the mixing estimates. C is the separation needed for the mixing bound.
All four can be chosen independently of the observation parameters. -/
structure MomentBudget (s : Scale) (B A P J C : ℝ) : Prop where
  contrast : 0 < A
  test : 0 < P
  mixing : 0 ≤ J
  separation : 1 ≤ C
  exponent : 0 ≤ s.β
  inner : A * P * (2 * C) ^ s.β ≤ B
  shell : J * A * P ≤ B
  outer : J * A ≤ B
  count : layerCountFactor + 1 ≤ B

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Linear test and its truncations for a single core cell. -/
structure CoreMoment (s : Scale) (μ : Measure Ω) (F : Ω → ℝ)
    (G : ℝ → Ω → ℝ) (P C : ℝ) : Prop where
  integrable : ∀ u : ℝ, s.TestRadius u → MemLp (G u) 2 μ
  empty : G 2 = 0
  ball : ∀ u : ℝ, s.TestRadius u →
    (∫ x, (F x - G u x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2
  shell : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
    (∫ x, (G u x - G (2 * u) x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2

namespace Tiling

/-- Exponent gained by an ordinary cell from its reflection symmetry. -/
def reflectionGain (N M : ℕ) (p : Position) : ℝ :=
  if p.2 ∈ ordinary N M p.1 then 1 else 0

theorem reflectionGain_ordinary {N M : ℕ} {p : Position}
    (ho : p.2 ∈ ordinary N M p.1) : reflectionGain N M p = 1 := ite_eq_left ho

theorem reflectionGain_exceptional {N M : ℕ} {p : Position}
    (he : p.2 ∈ exceptional N M p.1) : reflectionGain N M p = 0 :=
  ite_eq_right (Finset.mem_sdiff.mp he).2

namespace MaskedContrast

variable {N M K : ℕ} (D : MaskedContrast N M K Ω)

/-- All second moments used by the covariance bounds. Only the initial
strip, a single masked contrast at a time and linear tests are involved. -/
structure GridMoment (s : Scale) (μ : Measure Ω) (F : Ω → ℝ)
    (G : Position → ℝ → Ω → ℝ) (A P C : ℝ) : Prop where
  test : MemLp F 2 μ
  boundary : (∫ x, D.full (gridMask N M K).boundary x ^ 2 ∂μ) ≤
    (2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) ^ 2
  masked : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    (∫ x, D.corrected p ((gridMask N M K).region S) x ^ 2 ∂μ) ≤
      (A * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ))) ^ 2
  core : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    CoreMoment s μ F (G p) P C

/-- The three spatial mixing estimates, with the normalization of the
two-box bound distinct from the core annular estimate. -/
structure GridMixing (s : Scale) (μ : Measure Ω) (F : Ω → ℝ)
    (G : Position → ℝ → Ω → ℝ) (J C : ℝ) : Prop where
  boundary : MixingBound μ (D.full (gridMask N M K).boundary)
    (fun x => Real.cos (F x)) (J * s.L ^ (-s.q))
  core : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
    MixingBound μ (D.correctedIncrement p)
      (fun x => Real.cos (G p u x) - Real.cos (G p (2 * u) x))
      (J * (s.ratio / u) ^ (s.q + reflectionGain N M p))
  outer : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → 0 < p.val.1 →
    MixingBound μ (D.correctedIncrement p) (fun x => Real.cos (F x))
      (J * s.ratio ^ (s.q + reflectionGain N M p) * layerRadius (p.val.1 - 1) ^ (-s.q))

variable {D} {s : Scale} {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
    {G : Position → ℝ → Ω → ℝ} {B A P J C : ℝ}

/-- The initial strip is handled before the first cell is revealed. -/
theorem controlled_boundary
    (hb : MomentBudget s B A P J C) (hm : D.GridMoment s μ F G A P C)
    (hx : D.GridMixing s μ F G J C)
    (hL : MemLp (D.full (gridMask N M K).boundary) 2 μ) :
    |(D.table s μ (fun x => Real.cos (F x))).boundary| ≤
      B * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) :=
  Scale.boundary_of_covariance hb.contrast.le hb.mixing hb.outer hL
    (memLp_cos hm.test) hm.boundary (.of_forall fun _ => Real.abs_cos_le_one _) hx.boundary

private theorem budget_nonneg (hb : MomentBudget s B A P J C) : 0 ≤ B :=
  (add_nonneg layerCountFactor_pos.le zero_le_one).trans hb.count

/-- One core cell. No estimate is needed on a cell visible from the start. -/
theorem controlled_core
    (hb : MomentBudget s B A P J C) (hm : D.GridMoment s μ F G A P C)
    (hx : D.GridMixing s μ F G J C) (p : ↥(grid N K)) (hp : p.val.1 = 0)
    (hL : ∀ S, MemLp (D.corrected p ((gridMask N M K).region S)) 2 μ) :
    s.ControlledCore B (reflectionGain N M p)
      (D.cell s μ (fun x => Real.cos (F x)) p) := by
  by_cases hf : p.val ∈ frozen N M K
  · rw [D.cell_frozen _ _ _ p hf]
    refine ⟨0, Fin.elim0, Fin.elim0, 0, by simp, ?_, ?_, fun i => Fin.elim0 i⟩
    · simp only [Nat.cast_zero, zero_add]
      have hB : 1 ≤ B := (le_add_of_nonneg_left layerCountFactor_pos.le).trans hb.count
      exact one_le_mul_of_one_le_of_one_le hB (le_add_of_nonneg_right (Real.log_nonneg s.hN))
    · have := budget_nonneg hb
      have := s.strength_pos zero_lt_one
      have := s.ratio_pos
      rw [abs_zero]
      positivity
  have hlocal := hm.core p hf hp
  have hsize := hm.masked p hf
  simp only [hp, Nat.zero_sub, layerRadius, pow_zero] at hsize
  exact Scale.controlled_core_of_cosine hb.separation hb.exponent hb.contrast hb.test
    hb.mixing hb.inner hb.shell hb.count (D.memLp_correctedIncrement p hL) hm.test
    (D.integral_sq_correctedIncrement_le s p hL zero_lt_one hsize)
    hlocal.integrable hlocal.empty hlocal.ball hlocal.shell (hx.core p hf hp)
    (D.cell_corrected _ _ _ p)

/-- An outer cell uses the two-box mixing gain and the bounded cosine. -/
theorem controlled_outer
    (hb : MomentBudget s B A P J C) (hm : D.GridMoment s μ F G A P C)
    (hx : D.GridMixing s μ F G J C) (p : ↥(grid N K)) (hp : 0 < p.val.1)
    (hL : ∀ S, MemLp (D.corrected p ((gridMask N M K).region S)) 2 μ) :
    s.ControlledOuter B (reflectionGain N M p) (layerRadius (p.val.1 - 1))
      (D.cell s μ (fun x => Real.cos (F x)) p) := by
  have hd := layerRadius_one_le (p.val.1 - 1)
  have hd' := zero_lt_one.trans_le hd
  by_cases hf : p.val ∈ frozen N M K
  · rw [D.cell_frozen _ _ _ p hf]
    unfold Scale.ControlledOuter
    simp only [abs_zero]
    have := budget_nonneg hb
    have := s.strength_pos hd'
    have := s.ratio_pos
    positivity
  exact Scale.controlled_outer_of_covariance hd hb.contrast.le hb.mixing hb.outer
    (D.memLp_correctedIncrement p hL) (memLp_cos hm.test)
    (D.integral_sq_correctedIncrement_le s p hL hd' (hm.masked p hf))
    (.of_forall fun _ => Real.abs_cos_le_one _) (hx.outer p hf hp) (D.cell_corrected _ _ _ p)

end MaskedContrast
end Tiling
end UniqueCFT.Observation
end
