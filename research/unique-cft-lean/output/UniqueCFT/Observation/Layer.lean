module

public import UniqueCFT.Observation.CellEstimate
public import UniqueCFT.Observation.LayerData

/-! A common bound for a layer. Its two populations have the same weighted
size since exceptional cells lose one power of M/N but gain it in number. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

namespace Scale

/-- One layer contributes a screening term, a term proportional to its
radius and a term with the radial or shell weight W. -/
def layerBound (s : Scale) (B d W : ℝ) : ℝ :=
  2 * B ^ 2 * (s.N ^ 3 * (s.screen + d * s.distortion) + W * s.gain)

variable {s : Scale} {B d W σ : ℝ} {A : Layer}

private theorem block_bound (Z : Block) (hB : 0 ≤ B) (hd : 1 ≤ d) (hW : 0 ≤ W)
    (hsize : (Z.size : ℝ) ≤ B * s.N ^ 3)
    (hweighted : (Z.size : ℝ) * s.ratio ^ σ ≤ B * s.N ^ 3 * s.ratio)
    (h : ∀ i, s.ControlledReplacement B d (Z.cell i) ∧
      |(Z.cell i).corrected| ≤ B * W * s.amplitude * s.ratio ^ σ) :
    |Z.total| ≤ B ^ 2 * (s.N ^ 3 * (s.screen + d * s.distortion) + W * s.gain) := by
  have hN := s.N_pos
  have hd0 := zero_lt_one.trans_le hd
  have ha := s.amplitude_pos
  have hr := s.ratio_pos
  have hcost : 0 ≤ B * (s.screen + d * s.distortion) :=
    mul_nonneg hB (add_nonneg s.screen_pos.le (mul_nonneg hd0.le s.distortion_pos.le))
  have hraw (i : Fin Z.size) : |(Z.cell i).raw| ≤
      B * (s.screen + d * s.distortion) + B * W * s.amplitude * s.ratio ^ σ :=
    ((h i).1.raw_le hB hd).trans (add_le_add_right (h i).2 _)
  calc
    _ ≤ ∑ i, |(Z.cell i).raw| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Z.size : ℝ) *
        (B * (s.screen + d * s.distortion) + B * W * s.amplitude * s.ratio ^ σ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hraw i)
    _ = (Z.size : ℝ) * (B * (s.screen + d * s.distortion)) +
        ((Z.size : ℝ) * s.ratio ^ σ) * (B * W * s.amplitude) := by ring
    _ ≤ (B * s.N ^ 3) * (B * (s.screen + d * s.distortion)) +
        (B * s.N ^ 3 * s.ratio) * (B * W * s.amplitude) :=
      add_le_add (mul_le_mul_of_nonneg_right hsize hcost)
        (mul_le_mul_of_nonneg_right hweighted (by positivity))
    _ = B ^ 2 * (s.N ^ 3 * (s.screen + d * s.distortion) +
        W * (s.N ^ 3 * (s.amplitude * s.ratio))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left s.counted_gain hW) _) (sq_nonneg _)

/-- A single weighted count covers both the regular and exceptional strips. -/
theorem ControlledLayer.total_le {test : ℝ → Cell → Prop}
    (h : s.ControlledLayer B d test A) (hB : 0 ≤ B) (hd : 1 ≤ d) (hW : 0 ≤ W)
    (hc : ∀ σ : ℝ, σ ≤ 1 → ∀ z, test σ z →
      |z.corrected| ≤ B * W * s.amplitude * s.ratio ^ σ) :
    |A.total| ≤ s.layerBound B d W := by
  obtain ⟨h1, h0, ho, he⟩ := h
  have hN := s.N_pos
  have hr := s.ratio_pos
  have h0' : (A.exceptional.size : ℝ) ≤ B * s.N ^ 3 * s.ratio := by
    refine h0.trans_eq ?_
    unfold ratio
    field_simp
  have ho' := block_bound (s := s) (σ := 1) A.ordinary hB hd hW h1
    (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h1 hr.le)
    (fun i => ⟨(ho i).1, hc 1 le_rfl _ (ho i).2⟩)
  have he' := block_bound (s := s) (σ := 0) A.exceptional hB hd hW
    (h0'.trans (mul_le_of_le_one_right (by positivity) s.ratio_le_one))
    (by rw [Real.rpow_zero, mul_one]; exact h0')
    (fun i => ⟨(he i).1, hc 0 zero_le_one _ (he i).2⟩)
  exact ((abs_add_le _ _).trans (add_le_add ho' he')).trans_eq
    (by unfold layerBound; ring)

/-- Core bound, including the logarithm from the test annuli. -/
theorem core_total_le (hB : 0 ≤ B)
    (h : s.ControlledLayer B 1 (s.ControlledCore B) A) :
    |A.total| ≤ s.layerBound B 1 (B * (1 + Real.log s.N)) :=
  h.total_le hB le_rfl (mul_nonneg hB (add_nonneg zero_le_one (Real.log_nonneg s.hN)))
    fun _ hσ _ hz => hz.corrected_le hB hσ

/-- Outer bound at radius d with the summable two-box factor retained. -/
theorem outer_total_le (hB : 0 ≤ B) (hd : 1 ≤ d)
    (h : s.ControlledLayer B d (fun σ => s.ControlledOuter B σ d) A) :
    |A.total| ≤ s.layerBound B d (d ^ (1 - s.q)) :=
  h.total_le hB hd (Real.rpow_nonneg (zero_le_one.trans hd) _)
    fun _ _ _ hz => hz.corrected_le hB hd

end Scale
end UniqueCFT.Observation
end
