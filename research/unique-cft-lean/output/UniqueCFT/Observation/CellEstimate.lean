module

public import UniqueCFT.Observation.CellPower

/-! Summing the annuli read by a single core cell and extracting the
decaying radial factor for cells in the outer layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Scale

variable {s : Scale} {B σ d : ℝ} {z : Cell}

/-- Both local replacements are independent of the reflection gain. -/
theorem ControlledReplacement.raw_le (h : s.ControlledReplacement B d z)
    (hB : 0 ≤ B) (hd : 1 ≤ d) :
    |z.raw| ≤ B * (s.screen + d * s.distortion) + |z.corrected| := by
  have h1 := abs_sub_le z.raw z.localized z.corrected
  have h2 := abs_add_le (z.raw - z.corrected) z.corrected
  rw [sub_add_cancel] at h2
  have h3 := h.2.trans (mul_le_mul_of_nonneg_left (s.correction_le hd) hB)
  rw [mul_add]
  exact h2.trans (add_le_add_left (h1.trans (add_le_add h.1 h3)) _)

/-- Each shell and the terminal ball gain the same power. This also
covers a decomposition with no outer shells around the test. -/
theorem ControlledCore.corrected_le (h : s.ControlledCore B σ z)
    (hB : 0 ≤ B) (hσ : σ ≤ 1) :
    |z.corrected| ≤ B * (B * (1 + Real.log s.N)) * s.amplitude * s.ratio ^ σ := by
  obtain ⟨k, u, w, inner, he, hk, hi, hw⟩ := h
  let P := 1 + s.η + σ
  let A := B * s.strength 1 * s.ratio ^ P
  have hp : P ≤ s.β := (show 1 + s.η + σ ≤ 2 + s.η by linarith).trans s.hinner
  have ha : P ≤ s.q + σ := add_le_add_left s.hmix σ
  have hp0 := s.ratio_pos
  have hg0 := s.strength_pos zero_lt_one
  have hi' : |inner| ≤ A := hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp0 s.ratio_le_one hp) (mul_nonneg hB hg0.le))
  have hw' (i) : |w i| ≤ A := by
    obtain ⟨hu, hu', hwi⟩ := hw i
    exact hwi.trans (mul_le_mul_of_nonneg_left (shell_gain hp0 hu hu' ha hp)
      (mul_nonneg hB hg0.le))
  have hsum : |∑ i, w i| ≤ (k : ℝ) * A := by
    apply (Finset.abs_sum_le_sum_abs w _).trans
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw' i)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = |inner + ∑ i, w i| := congrArg abs he
    _ ≤ A + (k : ℝ) * A := (abs_add_le _ _).trans (add_le_add hi' hsum)
    _ = ((k : ℝ) + 1) * A := by ring
    _ ≤ B * (1 + Real.log s.N) * A := mul_le_mul_of_nonneg_right hk hA
    _ = _ := by
      unfold A P amplitude
      rw [Real.rpow_add hp0 (1 + s.η)]
      ring

/-- Outer layers receive the summable weight d^(1−q) uniformly in the
upper cutoff and in the location of layer interfaces. -/
theorem ControlledOuter.corrected_le (h : s.ControlledOuter B σ d z)
    (hB : 0 ≤ B) (hd : 1 ≤ d) :
    |z.corrected| ≤ B * d ^ (1 - s.q) * s.amplitude * s.ratio ^ σ := by
  have hd0 := zero_lt_one.trans_le hd
  have hp0 := s.ratio_pos
  have hg0 := s.strength_pos zero_lt_one
  have hp := Real.rpow_le_rpow_of_exponent_ge hp0 s.ratio_le_one (add_le_add_left s.hmix σ)
  calc
    _ ≤ B * s.strength d * s.ratio ^ (s.q + σ) * d ^ (-s.q) := h
    _ ≤ B * (d * s.strength 1) * s.ratio ^ (1 + s.η + σ) * d ^ (-s.q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (s.strength_le hd) hB) hp
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      unfold amplitude
      rw [Real.rpow_add hp0 (1 + s.η), sub_eq_add_neg (1 : ℝ) s.q,
        Real.rpow_add hd0, Real.rpow_one]
      ring

end UniqueCFT.Observation.Scale
end
