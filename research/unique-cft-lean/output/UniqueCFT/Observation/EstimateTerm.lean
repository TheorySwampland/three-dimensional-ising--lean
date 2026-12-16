module

public import UniqueCFT.Observation.Sum

/-! Comparison of the five component costs with the four-term observation
bound. The deformation and likelihood costs share the same small power of h. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Scale

/-- Component bounds with the cell-width accounting still visible. -/
theorem error_controls (s : Scale) :
    s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) ≤ s.error ∧
    s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) ≤ s.error ∧
    (1 + Real.log s.L) * (s.N ^ 3 * s.screen) ≤ s.error ∧
    s.L * (s.N ^ 3 * s.distortion) ≤ s.error ∧
    (1 + Real.log s.N) * s.gain ≤ s.error := by
  have hn := s.N_pos
  have hm := s.M_pos
  have hl := s.L_pos
  have hh := s.hh
  have hln := Real.log_nonneg s.hN
  have hll := Real.log_nonneg s.hL
  have he : s.error =
      s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) * s.N ^ s.δ +
      s.L * (s.N ^ 3 * s.distortion) +
      s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) +
      (1 + Real.log s.L) * (s.N ^ 3 * s.screen) +
      (1 + Real.log s.N) * s.gain := by
    have hd : s.L * (s.N ^ 3 * s.distortion) =
        s.M ^ 5 * s.N ^ 2 * s.L ^ 2 * s.N ^ s.δ * s.h ^ (1 - 2 * s.δ) := by
      unfold distortion
      field_simp
    rw [hd]
    unfold error observationError screen gain
    ring
  have h0 : 0 ≤ s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) := by positivity
  have h1 := le_mul_of_one_le_right h0 (Real.one_le_rpow s.hN s.hδ)
  have h2 : 0 ≤ s.L * (s.N ^ 3 * s.distortion) :=
    mul_nonneg hl.le (mul_nonneg (by positivity) s.distortion_pos.le)
  have h3 : 0 ≤ s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) := by positivity
  have h4 : 0 ≤ (1 + Real.log s.L) * (s.N ^ 3 * s.screen) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) s.screen_pos.le)
  have h5 : 0 ≤ (1 + Real.log s.N) * s.gain := mul_nonneg (by positivity) s.gain_pos.le
  rw [he]
  exact ⟨by linarith only [h1, h2, h3, h4, h5],
    by linarith only [h0, h1, h2, h4, h5],
    by linarith only [h0, h1, h2, h3, h5],
    by linarith only [h0, h1, h3, h4, h5],
    by linarith only [h0, h1, h2, h3, h4]⟩

/-- The total cell cost after summing the radial series and accounting for
the outer cutoff. No parameter other than q and B enters the coefficient. -/
theorem ControlledTable.total_le {s : Scale} {T : Table} {B ε F : ℝ}
    (h : s.ControlledTable B ε F T) (hB : 0 ≤ B) :
    |T.core.total + ∑ i, (T.outer i).total| ≤
      2 * B ^ 2 * (layerCountFactor + 1 + (B + radialMass s.q)) * s.error := by
  obtain ⟨_, _, hc, hd, hg⟩ := s.error_controls
  have hc' : (T.k : ℝ) + 1 ≤ layerCountFactor * (1 + Real.log s.L) := by
    rw [← h.dyadic]
    exact layer_count_le T.k
  have hs : ((T.k : ℝ) + 1) * (s.N ^ 3 * s.screen) ≤ layerCountFactor * s.error := by
    have hn := s.N_pos
    have hr := s.screen_pos
    apply (mul_le_mul_of_nonneg_right hc' (show 0 ≤ s.N ^ 3 * s.screen by positivity)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc layerCountFactor_pos.le
  have hm := radialMass_pos s.hq
  have hweight : B * (1 + Real.log s.N) + radialMass s.q ≤
      (B + radialMass s.q) * (1 + Real.log s.N) := by
    rw [add_mul]
    exact add_le_add_right (le_mul_of_one_le_right hm.le
      (le_add_of_nonneg_right (Real.log_nonneg s.hN))) _
  have hg' : (B * (1 + Real.log s.N) + radialMass s.q) * s.gain ≤
      (B + radialMass s.q) * s.error := by
    apply (mul_le_mul_of_nonneg_right hweight s.gain_pos.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (add_nonneg hB hm.le)
  apply (h.sum_le hB).trans
  rw [mul_assoc (2 * B ^ 2), add_mul (layerCountFactor + 1),
    add_mul layerCountFactor, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs hd) hg') (by positivity)

end UniqueCFT.Observation.Scale
end
