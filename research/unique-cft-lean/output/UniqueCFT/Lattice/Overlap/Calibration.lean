module

public import UniqueCFT.Lattice.Overlap.Cell
public import UniqueCFT.Lattice.Overlap.Input

/-! Choose a single auxiliary strength and window fraction. The same
choice controls the model, the input at another resolution, and the
joined readout on each truncated lattice box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation Observation.Gibbs
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {ν : CriticalState} {γ C L c ε d δ u R : ℝ}

/-- Joint site-wise smallness of the original and added observation doses. -/
def LocalDose (ν : CriticalState) (γ C c d δ : ℝ) : Prop :=
  ∀ u R : ℝ, 0 < u → u ≤ δ → 1 ≤ u * R →
    ∀ t w : ℝ, t ≤ C / varianceScale ν R →
      w ≤ 8 * c * u ^ (2 * γ - 3) / varianceScale ν R →
      t + w ≤ d / varianceScale ν (u * R)

theorem DoseBound.local (h : DoseBound ν γ) (C : ℝ) (hd : 0 < d) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ LocalDose ν γ C c d δ := by
  have hC : 0 < max 8 C := lt_of_lt_of_le (by norm_num) (le_max_left 8 C)
  obtain ⟨c, δ, hc, hδ, hδ', hb⟩ := h _ _ hC hd
  refine ⟨c, δ, hc, hδ, hδ', ?_⟩
  intro u R hu hsmall hs t w ht hw
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hv := (varianceScale_pos ν hR).le
  rw [add_comm]
  apply hb u R hu hsmall hs w t
  · apply hw.trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le)
        (Real.rpow_nonneg hu.le _)) hv
  · exact ht.trans (div_le_div_of_nonneg_right (le_max_right _ _) hv)

/-- The input has no auxiliary report but may have a different resolution. -/
theorem LocalDose.single (h : LocalDose ν γ C c d δ) (hc : 0 < c)
    (hu : 0 < u) (hsmall : u ≤ δ) (hs : 1 ≤ u * R)
    {t : ℝ} (ht : t ≤ C / varianceScale ν R) :
    t ≤ d / varianceScale ν (u * R) := by
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hv := varianceScale_pos ν hR
  simpa only [add_zero] using h u R hu hsmall hs t 0 ht (by positivity)

variable {D : Finset Site} {μ : Measure (Point 2)} {r : Point 2 → ↥D}
    {B : Type*} [NormedAddCommGroup B] {v : ↥D → B}

/-- Site inequality valid on the entire domain. The auxiliary contribution
vanishes outside the active part of the observation window. -/
theorem LocalDose.joined (h : LocalDose ν γ C c d δ) (hc : 0 < c)
    (hu : 0 < u) (hsmall : u ≤ δ) (hs : 1 ≤ u * R)
    (hm : μ ≤ volume) (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    (hv : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R) (i : ↥D) :
    ‖v i‖ ^ 2 + ‖extendDirection (auxiliary ν R γ c u μ r) i‖ ^ 2 ≤
      d / varianceScale ν (u * R) := by
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  apply h u R hu hsmall hs _ _ (hv i)
  by_cases hi : i ∈ activeSites μ r
  · rw [extendDirection, dite_eq_left hi]
    exact auxiliary_sq_le ν γ hR hc hu hm hr _
  · rw [extendDirection, dite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hv' := varianceScale_pos ν hR
    positivity

end UniqueCFT.Overlap
end
