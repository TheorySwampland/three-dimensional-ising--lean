module

public import UniqueCFT.Observation.PriorityGrid

/-! Screening and parameter correction on the actual physical masks.
The comparison of two models at a fixed mask is used twice, before
taking the difference of their masked increments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- A comparison at each endpoint of a switch costs at most the sum
of the two endpoint bounds. -/
theorem integral_abs_sub_le {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    {A : ℝ} (hx : (∫ x, |X x| ∂μ) ≤ A) (hy : (∫ x, |Y x| ∂μ) ≤ B) :
    (∫ x, |X x - Y x| ∂μ) ≤ A + B := by
  apply (integral_mono (hX.sub hY).abs (hX.abs.add hY.abs) (fun x => abs_sub _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add hX.abs hY.abs]
  exact add_le_add hx hy

namespace Tiling.MaskedContrast

variable {N M K : ℕ} (D : MaskedContrast N M K Ω)

/-- Difference upon adding the cell A to the visible physical region E. -/
def change (L : Set Space → Ω → ℝ) (A E : Set Space) : Ω → ℝ := L (E ∪ A) - L E

/-- The screening condition for the two signs of the parameter gives
the same estimate for their contrast, with the two costs added. -/
theorem screen_contrast {P Q R S : Set Space → Ω → ℝ} {A E : Set Space}
    (hp : Integrable (change P A E - change R A E) μ)
    (hq : Integrable (change Q A E - change S A E) μ)
    (hb : (∫ x, |change P A E x - change R A E x| ∂μ) ≤ B)
    (hc : (∫ x, |change Q A E x - change S A E x| ∂μ) ≤ B) :
    (∫ x, |change (P - Q) A E x - change (R - S) A E x| ∂μ) ≤ 2 * B := by
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (integral_abs_sub_le hp hq hb hc)
  congr 1
  ext x
  simp only [change, Pi.sub_apply]
  congr 1
  abel

/-- Deterministic estimates only. The first bound is on a switch in a
fixed model. The second compares two parameters on one and the same
input. The fractional factor allocates half the correction budget to
each endpoint of the switch. -/
structure Replacement (s : Scale) (μ : Measure Ω) (B : ℝ) : Prop where
  full : ∀ S, MemLp (D.full ((gridMask N M K).region S)) 2 μ
  localized : ∀ (p : ↥(grid N K)) S, MemLp (D.localized p ((gridMask N M K).region S)) 2 μ
  corrected : ∀ (p : ↥(grid N K)) S, MemLp (D.corrected p ((gridMask N M K).region S)) 2 μ
  screen : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S, p ∉ S →
    let E := (gridMask N M K).region S
    (∫ x, |change D.full ((gridMask N M K).cell p) E x -
      change (D.localized p) ((gridMask N M K).cell p) E x| ∂μ) ≤
        B * s.M ^ (-(s.j : ℝ))
  correction : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    let E := (gridMask N M K).region S
    (∫ x, |D.localized p E x - D.corrected p E x| ∂μ) ≤
      B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2

/-- Only finitely many deterministic masks occur. Bounds established for
all measurable regions restrict to these masks, using the geometric
disjointness of each cell and its predecessor set. -/
theorem Replacement.of_regions {s : Scale} (hN : 0 < N)
    (hfull : ∀ E : Set Space, MeasurableSet E → E ⊆ cube (2 ^ K) → MemLp (D.full E) 2 μ)
    (hloc : ∀ p : ↥(grid N K), ∀ E : Set Space, MeasurableSet E → E ⊆ cube (2 ^ K) →
      MemLp (D.localized p E) 2 μ)
    (hcor : ∀ p : ↥(grid N K), ∀ E : Set Space, MeasurableSet E → E ⊆ cube (2 ^ K) →
      MemLp (D.corrected p E) 2 μ)
    (hs : ∀ p : ↥(grid N K), p.val ∉ frozen N M K →
      ∀ E : Set Space, MeasurableSet E → E ⊆ cube (2 ^ K) → Disjoint ((gridMask N M K).cell p) E →
        (∫ x, |change D.full ((gridMask N M K).cell p) E x -
          change (D.localized p) ((gridMask N M K).cell p) E x| ∂μ) ≤
            B * s.M ^ (-(s.j : ℝ)))
    (hc : ∀ p : ↥(grid N K), p.val ∉ frozen N M K →
      ∀ E : Set Space, MeasurableSet E → E ⊆ cube (2 ^ K) →
        (∫ x, |D.localized p E x - D.corrected p E x| ∂μ) ≤
          B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2) :
    D.Replacement s μ B := by
  have hsub (S : Finset ↥(grid N K)) : (gridMask N M K).region S ⊆ cube (2 ^ K) :=
    ((gridMask N M K).region_mono (subset_univ S)).trans_eq (gridMask_univ hN M K)
  exact ⟨fun S => hfull _ (measurableSet_gridMask_region M S) (hsub S),
    fun p S => hloc p _ (measurableSet_gridMask_region M S) (hsub S),
    fun p S => hcor p _ (measurableSet_gridMask_region M S) (hsub S),
    fun p hp S hS => hs p hp _ (measurableSet_gridMask_region M S) (hsub S)
      (gridMask_disjoint hN hp hS),
    fun p hp S => hc p hp _ (measurableSet_gridMask_region M S) (hsub S)⟩

variable [IsProbabilityMeasure μ] {s : Scale} {F : Ω → ℝ}

/-- Apply the two estimates at the revealed masks. The cell being
revealed is disjoint from its predecessor mask, except for the frozen
boundary where the cell contribution is identically zero. -/
theorem controlled_replacement (hr : D.Replacement s μ B)
    (hB : 0 ≤ B) (hF : MemLp F 2 μ) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) (p : ↥(grid N K)) :
    s.ControlledReplacement B (layerRadius (p.val.1 - 1)) (D.cell s μ F p) := by
  by_cases hp : p.val ∈ frozen N M K
  · rw [D.cell_frozen _ _ _ p hp]
    have := s.M_pos
    have := s.N_pos
    have := s.L_pos
    have := s.hh
    simp only [Scale.ControlledReplacement, sub_self, abs_zero, Scale.screen, Scale.correction,
      layerRadius]
    constructor <;> positivity
  rw [D.cell_eq]
  apply s.controlled_priorityCell hr.full (hr.localized p) (hr.corrected p) hF hf p
  · intro S hs
    simp only [cellIncrement, Mask.region_insert]
    exact hr.screen p hp S hs
  · intro S _
    have hi (T : Finset ↥(grid N K)) :=
      ((hr.localized p T).sub (hr.corrected p T)).integrable (by norm_num)
    have hc (T : Finset ↥(grid N K)) :=
      hr.correction p hp T
    have ht := integral_abs_sub_le (hi (insert p S)) (hi S) (hc (insert p S)) (hc S)
    rw [add_halves] at ht
    simp only [cellIncrement, Pi.sub_apply]
    simpa only [Pi.sub_apply, sub_sub_sub_comm] using ht

end Tiling.MaskedContrast

end UniqueCFT.Observation
end
