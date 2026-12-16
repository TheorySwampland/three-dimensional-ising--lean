module

public import UniqueCFT.Observation.EstimateTerm

/-! Final assembly of the finite observation estimate. The observation
parameters stay fixed while the additive microscopic errors vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

variable {s : Scale} {T : Table} {B ε F : ℝ}

/-- A table with positive or zero microscopic allowances yields a bound
with three such allowances, one for each aggregate approximation. -/
theorem Scale.ControlledTable.estimate (h : s.ControlledTable B ε F T) (hB : 1 ≤ B) :
    |F| ≤ estimateConstant B s.q * s.error + 3 * ε := by
  have hB0 := zero_le_one.trans hB
  obtain ⟨hfd, hb, _⟩ := s.error_controls
  have h1 : |F - T.covariance / (2 * s.h)| ≤ 4 * B ^ 2 * s.error + ε := by
    apply h.difference.trans
    apply add_le_add_left
    rw [mul_assoc (4 * B ^ 2 * s.N ^ 8), mul_assoc (4 * B ^ 2),
      ← mul_assoc (s.N ^ 8)]
    exact mul_le_mul_of_nonneg_left hfd (by positivity)
  have h2 : |T.boundary| ≤ B * s.error + ε := by
    apply h.boundary.trans
    apply add_le_add_left
    rw [mul_assoc (B * s.N ^ 4), mul_assoc B, ← mul_assoc (s.N ^ 4)]
    exact mul_le_mul_of_nonneg_left hb hB0
  let V := T.core.total + ∑ i, (T.outer i).total
  let D := T.covariance / (2 * s.h)
  have h3 : |D - (T.boundary + V)| ≤ ε := h.telescope
  have h4 : |V| ≤ 2 * B ^ 2 * (layerCountFactor + 1 + (B + radialMass s.q)) * s.error :=
    h.total_le hB0
  have h5 : |F| ≤ |F - D| + |D - (T.boundary + V)| + (|T.boundary| + |V|) := by
    calc
      _ = |F - (T.boundary + V) + (T.boundary + V)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub_le _ D _) (abs_add_le _ _))
  apply (h5.trans (add_le_add (add_le_add h1 h3) (add_le_add h2 h4))).trans_eq
  unfold estimateConstant
  ring

/-- The finite-cell estimate with arbitrary microscopic precision.
The layer count and all the cell data may depend on ε. -/
theorem estimate (hB : 1 ≤ B)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ T : Table, s.ControlledTable B ε F T) :
    |F| ≤ estimateConstant B s.q * s.error := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT⟩ := ht (ε / 3) (by positivity)
  exact (hT.estimate hB).trans_eq (by ring)

end UniqueCFT.Observation
end
