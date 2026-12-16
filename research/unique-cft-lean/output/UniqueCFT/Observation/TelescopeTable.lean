module

public import UniqueCFT.Observation.MaskReplacement
public import UniqueCFT.Observation.TelescopeDensity

/-! Assemble the physical observation table. The microscopic comparison
may carry an additive allowance, whereas the priority decomposition and
the cell counts in the original grid are exact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedContrast

open MeasureTheory ProbabilityTheory

variable {N M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (D : MaskedContrast N M K Ω)
    (s : Scale) {μ : Measure Ω} {F : Ω → ℝ} {B ε Q : ℝ}

/-- Assemble a controlled table from raw screening and deformation bounds
on deterministic masks, an exterior estimate and the bounds on corrected
cell covariances. -/
theorem controlled_table [IsProbabilityMeasure μ]
    (hN : s.N = N) (hM : s.M = M) (hB : 960 ≤ B) (hL : layerRadius K = s.L)
    (hε : 0 ≤ ε) (hF : MemLp F 2 μ) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (hr : D.Replacement s μ B)
    (hd : |Q - (D.table s μ F).covariance / (2 * s.h)| ≤
      4 * B ^ 2 * s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) + ε)
    (hb : |(D.table s μ F).boundary| ≤ B * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) + ε)
    (hco : ∀ z ∈ ordinary N M 0, s.ControlledCore B 1 (D.cell s μ F (0, z)))
    (hce : ∀ z ∈ exceptional N M 0, s.ControlledCore B 0 (D.cell s μ F (0, z)))
    (hao : ∀ i : Fin K, ∀ z ∈ ordinary N M (i.val + 1),
      s.ControlledOuter B 1 (layerRadius i.val) (D.cell s μ F (i.val + 1, z)))
    (hae : ∀ i : Fin K, ∀ z ∈ exceptional N M (i.val + 1),
      s.ControlledOuter B 0 (layerRadius i.val) (D.cell s μ F (i.val + 1, z))) :
    s.ControlledTable B ε Q (D.table s μ F) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  apply controlled_gridTable (f := D.cell s μ F) hN hM hB hL hd hb _ _ hco hce hao hae
  · change |covariance (D.full (cube (2 ^ K))) F μ / (2 * s.h) -
      (covariance (D.full (gridMask N M K).boundary) F μ / (2 * s.h) +
        ∑ p ∈ grid N K, (D.cell s μ F p).raw)| ≤ ε
    rw [D.telescope_grid s hn hr.full hF, sub_self, abs_zero]
    exact hε
  · intro p hp
    exact D.controlled_replacement hr (by linarith) hF hf ⟨p, hp⟩

variable {X : Type*} [MeasurableSpace X] {Γ : Measure X} {u v w f : X → ℝ} {Y : Ω → X}

/-- The likelihood estimate in the original probability coupling gives
the difference field of the controlled table, with zero additive error. -/
theorem table_difference (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hw' : LogSquareBound Γ u w (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hm : AEMeasurable f Γ) (hf : ∀ᵐ x ∂Γ, |f x| ≤ 1)
    (hY : MeasurePreserving Y μ (densityMeasure Γ u))
    (ht : D.full (cube (2 ^ K)) =ᵐ[μ] fun ω => Real.log (v (Y ω)) - Real.log (w (Y ω))) :
    |(expectation Γ v f - expectation Γ w f) / (2 * s.h) -
      (D.table s μ (f ∘ Y)).covariance / (2 * s.h)| ≤
      4 * B ^ 2 * s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) := by
  have h := likelihood_difference_holder hu hv hw hv' hw' hm hf s.hh
  rw [logCovariance_eq_coupled hu hv hw hv' hw' hm hf hY ht] at h
  exact h

end UniqueCFT.Observation.Tiling.MaskedContrast
end
