module

public import StressTensor.Lower.Estimate
import Mathlib.Tactic.FieldSimp

/-! Rescaled predictions on all round shells and a matching lower bound
for the operator from the double-mirror sector to the exterior. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open UniqueCFT.Radial StressTensor.Shear
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ R r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {B : Insertion μ} {w : ℝ → Ambient μ}

/-- The actual exterior representative in cubic units. -/
def cubic (w : ℝ → Ambient μ) (R : ℝ) : Ambient μ := R^3 • predict R (w R)

theorem cubic_norm (w : ℝ → Ambient μ) (hR : 0 < R) :
    ‖cubic w R‖ = R^3 * ‖predict R (w R)‖ := by
  rw [cubic, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR _)]

theorem paired_projection (hw : LocalReading hμ w) (hr : 0 < r) (hb : r ≤ R) :
    predict R (w r) = predict R (w R) :=
  predict_eq_of_pair (hw.paired r R hr hb)

theorem cubic_compatibility (hw : LocalReading hμ w) (hr : 0 < r) (hb : r ≤ R) :
    (R / r)^3 • predict R (cubic w r) = cubic w R := by
  have he : predict R (predict r (w r)) = predict R (w R) := by
    apply predict_eq_of_pair
    intro G hG
    have hsub : outside R ⊆ outside r := fun _ h => lt_of_le_of_lt hb h
    rw [predict_inner _ (localSpace_mono μ hsub hG), hw.paired r R hr hb G hG]
  rw [cubic, map_smul, he, smul_smul, ← mul_pow, div_mul_cancel₀ _ hr.ne', cubic]

theorem cubic_bounds (hm : Magnetic μ Δ) (hl : Linear B)
    (ho : ShearOrbit B w) (hr : Reads B) (hw : LocalReading hμ w) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → c ≤ ‖cubic w R‖ ∧ ‖cubic w R‖ ≤ C := by
  obtain ⟨c,hc,hh⟩ := lower_prediction hμ hm hl ho hr
  obtain ⟨C,hC⟩ := hw.bound
  have hu (R : ℝ) (hR : 0 < R) : R^3 * ‖predict R (w R)‖ ≤ C := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hR _)).mp ((predict_norm_le R _).trans (hC R hR))
  refine ⟨c,C,hc,hc.trans_le ((hh 1 one_pos).trans (hu 1 one_pos)),fun R hR => ?_⟩
  rw [cubic_norm w hR]
  exact ⟨hh R hR,hu R hR⟩

/-- A unit vector in the local sector witnesses the lower bound at every
pair of radii. No simplicity or spectral gap is used. -/
theorem transfer_lower (hm : Magnetic μ Δ) (hl : Linear B)
    (ho : ShearOrbit B w) (hrd : Reads B) (hw : LocalReading hμ w) :
    ∃ b : ℝ, 0 < b ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ∃ F ∈ localSpace μ (inside r), LocalSector hμ F ∧ ‖F‖ = 1 ∧
        b * (r / R)^3 ≤ ‖predict R F‖ := by
  obtain ⟨c,hc,hh⟩ := lower_prediction hμ hm hl ho hrd
  obtain ⟨C,hC⟩ := hw.bound
  have hn (r : ℝ) (hr : 0 < r) : 0 < ‖w r‖ :=
    pos_of_mul_pos_right ((hc.trans_le (hh r hr)).trans_le
      (mul_le_mul_of_nonneg_left (predict_norm_le r _) (pow_nonneg hr.le _))) (pow_nonneg hr.le _)
  have hCp : 0 < C := by
    simpa only [one_pow, div_one] using (hn 1 one_pos).trans_le (hC 1 one_pos)
  refine ⟨c / C, div_pos hc hCp, fun r R hr hb => ?_⟩
  have hR := hr.trans_le hb
  have hp := hn r hr
  refine ⟨‖w r‖⁻¹ • w r, (localSpace μ (inside r)).smul_mem _ (hw.supported r hr),
    ?_, ?_, ?_⟩
  · have h := hw.character r hr
    constructor
    · rw [map_smul, h.even]
    · rw [map_smul, h.first, smul_neg]
    · rw [map_smul, h.second, smul_neg]
    · rw [map_smul, h.third]
    · rw [map_smul, h.swap]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  rw [map_smul, paired_projection hw hr hb, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (hC r hr)
    (mul_nonneg (div_pos hc hCp).le (pow_nonneg (div_pos hr hR).le _))).trans ?_
  rw [show c / C * (r / R)^3 * (C / r^3) = c / R^3 by field_simp]
  exact (div_le_iff₀ (pow_pos hR _)).mpr (by rw [mul_comm]; exact hh R hR)

end StressTensor.Lower
end
