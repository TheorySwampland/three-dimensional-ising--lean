module

public import UniqueCFT.Observation.MaskParameterGrid
public import UniqueCFT.Observation.MaskReplacement
public import UniqueCFT.Observation.Entropy.Sum

/-! Local deformation bounds on the coupled input law. The observation
held fixed in each comparison may use an arbitrary deterministic mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- An L² Hölder estimate for the log likelihood with a fixed input.
The norm is taken on that input's probability space. -/
def LogDeformation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℓ : Point 2 → Ω → ℝ) (C R α : ℝ) : Prop :=
  ∀ b c : Point 2, radius b ≤ R → radius c ≤ R →
    MemLp (ℓ b - ℓ c) 2 μ ∧
      (∫ x, (ℓ b x - ℓ c x) ^ 2 ∂μ) ≤ (C * radius (b - c) ^ α) ^ 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℓ : Point 2 → Ω → ℝ}
    {C R α : ℝ} {b c : Point 2}

theorem LogDeformation.of_l2Bound
    (h : ∀ b c : Point 2, radius b ≤ R → radius c ≤ R →
      L2Bound μ (ℓ b - ℓ c) (C * radius (b - c) ^ α)) :
    LogDeformation μ ℓ C R α :=
  fun b c hb hc => ⟨(h b c hb hc).memLp, (h b c hb hc).integral_le⟩

theorem LogDeformation.integral_abs_le [IsProbabilityMeasure μ]
    (h : LogDeformation μ ℓ C R α) (hC : 0 ≤ C)
    (hb : radius b ≤ R) (hc : radius c ≤ R) :
    (∫ x, |ℓ b x - ℓ c x| ∂μ) ≤ C * radius (b - c) ^ α := by
  have hr : 0 ≤ radius (b - c) := Real.sqrt_nonneg _
  exact integral_abs_le_of_sq (h b c hb hc).1 (by positivity) (h b c hb hc).2

namespace Tiling

variable {N K : ℕ} {s : Scale} {A B c₀ : ℝ}

/-- Compare the exact and linearized models at one sign, without taking
a difference of the masks. -/
theorem parameter_correction [IsProbabilityMeasure μ]
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hδ : s.δ ≤ 1) (hC : 0 ≤ C) (hb : sqLength b = s.h ^ 2)
    (p : ↥(grid N K))
    (hd : LogDeformation μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    (∫ x, |ℓ (gridParameter N p b) x - ℓ (signedParameter N p b) x| ∂μ) ≤
      C * (3 : ℝ) ^ (1 - s.δ) *
        (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) := by
  obtain ⟨h₁, h₂⟩ := parameters_in_ball hN hL hsmall hc hb p
  have hm := s.M_pos
  have hw := width_eq_scale hN p.val.1
  have hn := s.N_pos
  have hl := s.L_pos
  have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
  refine (hd.integral_abs_le (by positivity) h₁ h₂).trans ?_
  have he := gridParameter_error hN hL hsmall hb p
  rw [hw] at he
  have hpow := Real.rpow_le_rpow (show 0 ≤ radius _ from Real.sqrt_nonneg _) he
    (sub_nonneg.mpr hδ)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * s.M ^ 5)).trans_eq (by ring)

/-- Both signs together consume half of the deterministic increment
budget. The other half is reserved for the opposite endpoint of a switch. -/
theorem contrast_correction [IsProbabilityMeasure μ]
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hδ : s.δ ≤ 1) (hC : 0 ≤ C) (hB : 4 * C * (3 : ℝ) ^ (1 - s.δ) ≤ B)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hd : LogDeformation μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    (∫ x, |(ℓ (gridParameter N p b) x - ℓ (gridParameter N p (-b)) x) -
      (ℓ (signedParameter N p b) x - ℓ (signedParameter N p (-b)) x)| ∂μ) ≤
      B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2 := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have hi (v : Point 2) (hv : sqLength v = s.h ^ 2) :
      Integrable (ℓ (gridParameter N p v) - ℓ (signedParameter N p v)) μ := by
    obtain ⟨h₁, h₂⟩ := parameters_in_ball hN hL hsmall hc hv p
    exact (hd _ _ h₁ h₂).1.integrable (by norm_num)
  have ht := integral_abs_sub_le (hi _ hb) (hi _ hb')
    (parameter_correction hN hL hsmall hc hδ hC hb p hd)
    (parameter_correction hN hL hsmall hc hδ hC hb' p hd)
  refine (le_trans (le_of_eq ?_) ht).trans ?_
  · congr 1
    ext x
    simp only [Pi.sub_apply, sub_sub_sub_comm]
  · have hm := s.M_pos
    have hn := s.N_pos
    have hl := s.L_pos
    have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
    have hn' : 0 ≤ s.M ^ 5 *
        (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hB hn']

/-- The L² estimate for each corrected contrast uses the separation
2rh of the two linearized parameters and the original coupled input. -/
theorem corrected_contrast_sq
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hC : 0 ≤ C) (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ A)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hd : LogDeformation μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    (∫ x, (ℓ (signedParameter N p b) x - ℓ (signedParameter N p (-b)) x) ^ 2 ∂μ) ≤
      (A * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ))) ^ 2 := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have hm := s.M_pos
  have hn := s.N_pos
  have hh := s.hh
  have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
  refine (hd _ _ (parameters_in_ball hN hL hsmall hc hb p).2
    (parameters_in_ball hN hL hsmall hc hb' p).2).2.trans ?_
  rw [radius_signedParameter_sub hN hb, width_eq_scale hN,
    Real.mul_rpow (by norm_num) (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hA (by positivity :
    0 ≤ s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ)))
  ring

end Tiling

end UniqueCFT.Observation
end
