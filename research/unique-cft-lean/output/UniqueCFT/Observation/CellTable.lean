module

public import UniqueCFT.Observation.CellGrid
public import UniqueCFT.Observation.TelescopeTable
public import UniqueCFT.Observation.Estimate

/-! From deterministic masked likelihoods and physical mixing to the final
table. The test is now the cosine of a linear observation, on the original
probability space. No covariance or numerical error for each cell remains
as a hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedContrast

open MeasureTheory ProbabilityTheory

variable {N M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {D : MaskedContrast N M K Ω}
    {s : Scale} {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
    {G : Position → ℝ → Ω → ℝ} {B A P J C ε Q : ℝ}

/-- A physical grid with controlled deterministic replacements, second
moments and mixing yields a table with exactly the required cell counts
and reflection exponents. -/
theorem controlled_grid
    (hN : s.N = N) (hM : s.M = M) (hB : 960 ≤ B) (hL : layerRadius K = s.L)
    (hε : 0 ≤ ε) (hb : MomentBudget s B A P J C)
    (hr : D.Replacement s μ B) (hm : D.GridMoment s μ F G A P C)
    (hx : D.GridMixing s μ F G J C)
    (hd : |Q - (D.table s μ (fun x => Real.cos (F x))).covariance / (2 * s.h)| ≤
      4 * B ^ 2 * s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) + ε) :
    s.ControlledTable B ε Q (D.table s μ (fun x => Real.cos (F x))) := by
  refine D.controlled_table s hN hM hB hL hε (memLp_cos hm.test)
    (.of_forall fun _ => Real.abs_cos_le_one _) hr hd ?_ ?_ ?_ ?_ ?_
  · have ht := hr.full ∅
    rw [Mask.region_empty] at ht
    exact (controlled_boundary hb hm hx ht).trans (le_add_of_nonneg_right hε)
  · intro z hz
    let p : ↥(grid N K) := ⟨(0, z), mem_grid.mpr
      ⟨Nat.zero_le K, ordinary_subset _ _ _ hz⟩⟩
    have h := controlled_core hb hm hx p rfl (hr.corrected p)
    rw [reflectionGain_ordinary (p := p.val) hz] at h
    exact h
  · intro z hz
    let p : ↥(grid N K) := ⟨(0, z), mem_grid.mpr
      ⟨Nat.zero_le K, exceptional_subset _ _ _ hz⟩⟩
    have h := controlled_core hb hm hx p rfl (hr.corrected p)
    rw [reflectionGain_exceptional (p := p.val) hz] at h
    exact h
  · intro i z hz
    let p : ↥(grid N K) := ⟨(i.val + 1, z), mem_grid.mpr
      ⟨i.isLt, ordinary_subset _ _ _ hz⟩⟩
    have h := controlled_outer hb hm hx p (Nat.succ_pos _) (hr.corrected p)
    rw [reflectionGain_ordinary (p := p.val) hz] at h
    exact h
  · intro i z hz
    let p : ↥(grid N K) := ⟨(i.val + 1, z), mem_grid.mpr
      ⟨i.isLt, exceptional_subset _ _ _ hz⟩⟩
    have h := controlled_outer hb hm hx p (Nat.succ_pos _) (hr.corrected p)
    rw [reflectionGain_exceptional (p := p.val) hz] at h
    exact h

variable {X : Type*} [MeasurableSpace X] {Γ : Measure X} {u v w f : X → ℝ} {Y : Ω → X}

/-- Apply the symmetric likelihood comparison on the same coupling as the
whole grid. The only additive allowance concerns passage from the actual
difference quotient to the target Q. -/
theorem controlled_grid_of_density
    (hN : s.N = N) (hM : s.M = M) (hB : 960 ≤ B) (hL : layerRadius K = s.L)
    (hb : MomentBudget s B A P J C) (hr : D.Replacement s μ B)
    (hm : D.GridMoment s μ (f ∘ Y) G A P C) (hx : D.GridMixing s μ (f ∘ Y) G J C)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hw' : LogSquareBound Γ u w (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hf : AEMeasurable f Γ) (hY : MeasurePreserving Y μ (densityMeasure Γ u))
    (ht : D.full (cube (2 ^ K)) =ᵐ[μ] fun ω => Real.log (v (Y ω)) - Real.log (w (Y ω)))
    (hQ : |Q - (expectation Γ v (Real.cos ∘ f) - expectation Γ w (Real.cos ∘ f)) /
      (2 * s.h)| ≤ ε) :
    s.ControlledTable B ε Q (D.table s μ (Real.cos ∘ f ∘ Y)) := by
  have hd := D.table_difference s hu hv hw hv' hw' (f := Real.cos ∘ f)
    (Real.continuous_cos.measurable.comp_aemeasurable hf)
    (.of_forall fun _ => Real.abs_cos_le_one _) hY ht
  apply controlled_grid hN hM hB hL ((abs_nonneg _).trans hQ) hb hr hm hx
  exact (abs_sub_le _ _ _).trans ((add_le_add hQ hd).trans_eq (add_comm _ _))

end UniqueCFT.Observation.Tiling.MaskedContrast
end
