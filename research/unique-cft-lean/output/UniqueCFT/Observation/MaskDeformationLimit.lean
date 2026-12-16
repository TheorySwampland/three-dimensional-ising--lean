module

public import UniqueCFT.Observation.MaskDeformation
public import UniqueCFT.Observation.MaskReplacementLimit

/-! Microscopic versions of the local correction and corrected contrast
estimates. Only the particular parameters for each fixed cell are used,
so no uniform convergence over a continuum of parameters is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The L² deformation estimate is required separately for each pair of
parameters, allowing the microscopic sample space to vary. -/
def LimLogDeformation (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (ℓ : ∀ i, Point 2 → Ω i → ℝ) (C R α : ℝ) : Prop :=
  ∀ b c : Point 2, radius b ≤ R → radius c ≤ R →
    LimL2Bound l μ (fun i => ℓ i b - ℓ i c) (C * radius (b - c) ^ α)

variable {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {ℓ : ∀ i, Point 2 → Ω i → ℝ}
    {C R α : ℝ}

theorem LimLogDeformation.of_eventually (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, LogDeformation (μ i) (ℓ i) C R α) :
    LimLogDeformation l μ ℓ C R α := by
  intro b c hb hc
  apply LimL2Bound.of_eventually
  filter_upwards [h] with i hi
  have hr : 0 ≤ radius (b - c) := Real.sqrt_nonneg _
  exact L2Bound.of_integral_le (hi b c hb hc).1 (by positivity) (hi b c hb hc).2

namespace Tiling

variable {Ω' : Type*} {N K : ℕ} {s : Scale} {A B c₀ : ℝ} {b : Point 2}

/-- Exact local coordinates and linearized coordinates in a fixed mask. -/
def exactContrast (N : ℕ) (p : Position) (b : Point 2) (f : Point 2 → Ω' → ℝ) : Ω' → ℝ :=
  f (gridParameter N p b) - f (gridParameter N p (-b))

def signedContrast (N : ℕ) (p : Position) (b : Point 2) (f : Point 2 → Ω' → ℝ) : Ω' → ℝ :=
  f (signedParameter N p b) - f (signedParameter N p (-b))

theorem lim_parameter_correction
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hδ : s.δ ≤ 1) (hC : 0 ≤ C) (hb : sqLength b = s.h ^ 2)
    (p : ↥(grid N K))
    (hd : LimLogDeformation l μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    LimL2Bound l μ (fun i => ℓ i (gridParameter N p b) - ℓ i (signedParameter N p b))
      (C * (3 : ℝ) ^ (1 - s.δ) *
        (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ))) := by
  obtain ⟨h₁, h₂⟩ := parameters_in_ball hN hL hsmall hc hb p
  have hm := s.M_pos
  have hn := s.N_pos
  have hl := s.L_pos
  have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
  apply (hd _ _ h₁ h₂).mono
  have he := gridParameter_error hN hL hsmall hb p
  rw [width_eq_scale hN] at he
  have hpow := Real.rpow_le_rpow (show 0 ≤ radius _ from Real.sqrt_nonneg _) he
    (sub_nonneg.mpr hδ)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * s.M ^ 5)).trans_eq (by ring)

theorem lim_contrast_correction
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hδ : s.δ ≤ 1) (hC : 0 ≤ C) (hB : 4 * C * (3 : ℝ) ^ (1 - s.δ) ≤ B)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hd : LimLogDeformation l μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    LimL2Bound l μ (fun i => exactContrast N p b (ℓ i) - signedContrast N p b (ℓ i))
      (B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2) := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have h := (lim_parameter_correction hN hL hsmall hc hδ hC hb p hd).sub
    (lim_parameter_correction hN hL hsmall hc hδ hC hb' p hd)
  refine (h.congr ?_).mono ?_
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => sub_sub_sub_comm _ _ _ _
  · have hm := s.M_pos
    have hn := s.N_pos
    have hl := s.L_pos
    have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
    have hn' : 0 ≤ s.M ^ 5 *
        (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hB hn']

theorem lim_corrected_contrast
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ A)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hd : LimLogDeformation l μ ℓ (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)) :
    LimL2Bound l μ (fun i => signedContrast N p b (ℓ i))
      (A * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ))) := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have hm := s.M_pos
  have hn := s.N_pos
  have hh := s.hh
  have hr : 0 ≤ layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
  refine (hd _ _ (parameters_in_ball hN hL hsmall hc hb p).2
    (parameters_in_ball hN hL hsmall hc hb' p).2).mono ?_
  rw [radius_signedParameter_sub hN hb, width_eq_scale hN,
    Real.mul_rpow (by norm_num) (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hA (by positivity :
    0 ≤ s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ)))
  ring

end Tiling

end UniqueCFT.Observation
end
