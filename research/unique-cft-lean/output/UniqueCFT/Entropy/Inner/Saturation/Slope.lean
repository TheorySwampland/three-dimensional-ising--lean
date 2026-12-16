module

public import UniqueCFT.Entropy.Inner.Saturation.Budget
public import UniqueCFT.Entropy.Contact.Arm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Identifying the extended slope after the budget has forced
finiteness. The short-arm estimate and the finite-arm law are obtained
at the same radius, with no prior uniform bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

variable {d : ℝ → ℝ → ℝ} {g a b : ℝ}

theorem ArmLaw.le_slope (h : ArmLaw d g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d a b ≤ a * armSlope d := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    simpa only [zero_mul] using h.le_mul (u := 0) le_rfl hb
  have ht := (div_le_iff₀ ha).mp (h.ratio_le_slope ha)
  rw [mul_comm] at ht
  exact (h.le_limit ha.le hb).trans ht

/-- The optimal short-arm bound follows from the same finite-arm law. -/
theorem ArmLaw.sharp (h : ArmLaw d g) : ArmLaw d (armSlope d) where
  nonneg := h.nonneg
  mono := h.mono
  chain := h.chain
  bound u v hu hv := by
    rw [min_mul_of_nonneg _ _ h.slope_nonneg]
    exact le_min (h.le_slope hu hv) ((h.symm hu hv).trans_le (h.le_slope hv hu))

namespace Inner.Saturation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r : ℝ}

def relativeCut (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r a b : ℝ) :=
  cutContact Ω M r 0 (b*r) (a*r)

theorem relativeCut_mono (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1) (hr : 0 < r)
    (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ a') (hb' : b ≤ b') :
    relativeCut Ω M r a b ≤ relativeCut Ω M r a' b' := by
  unfold relativeCut
  refine (hn.monotone_right _ (mul_le_mul_of_nonneg_right ha' hr.le)).trans ?_
  rw [hn.swap hΩ _ (mul_pos hb hr) (mul_pos (ha.trans_le ha') hr),
    hn.swap hΩ _ (mul_pos (hb.trans_le hb') hr) (mul_pos (ha.trans_le ha') hr)]
  apply PulseWord.Algebra.chargeAt_mono
  apply hn.isotone
  rw [leftAt_zero,leftAt_zero]
  exact leftArm_mono _ (mul_le_mul_of_nonneg_right hb' hr.le)

theorem relativeCut_bound (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1) (hr : 0 < r)
    (hs : contactSlope (relativeCut Ω M r) ≠ ⊤) :
    ContactBound Ω M r ((contactSlope (relativeCut Ω M r)).toReal / r) := by
  intro u v hu hv
  have ht := contactSlope_bound hs (relativeCut_mono hn hΩ hr)
    (div_pos hv hr) (div_pos hu hr)
  rwa [relativeCut,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne',
    min_div_div_right hr.le,min_comm,div_mul_eq_mul_div,mul_div_assoc] at ht

theorem relativeCut_slope_le (hr : 0 < r) (hb : ContactBound Ω M r g) :
    contactSlope (relativeCut Ω M r) ≤ ENNReal.ofReal (r*g) := by
  refine iSup_le fun p => iSup_le fun q => ?_
  have hp := length_pos p
  have hq := length_pos q
  rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr (lt_min hp hq)).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (lt_min hp hq).le,← mul_assoc,min_mul_of_nonneg _ _ hr.le,min_comm]
  exact hb _ _ (mul_pos hq hr) (mul_pos hp hr)

theorem relativeCut_identify [SeparableSpace H] (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1)
    (hr : 0 < r) (hs : contactSlope (relativeCut Ω M r) ≠ ⊤) :
    ArmLaw (netContact Ω M r) ((contactSlope (relativeCut Ω M r)).toReal / r) ∧
      contactSlope (relativeCut Ω M r) = ENNReal.ofReal (r * armSlope (netContact Ω M r)) := by
  have hb := relativeCut_bound hn hΩ hr hs
  have hl := hn.armLaw hΩ (by positivity) hb
  refine ⟨hl,le_antisymm (relativeCut_slope_le hr ?_) ?_⟩
  · intro u v hu hv
    rw [← hb.ofReal_netContact hu hv]
    exact ENNReal.ofReal_le_ofReal (hl.sharp.bound _ _ hu.le hv.le)
  · have ht := (le_div_iff₀ hr).mp hl.slope_bound
    rw [mul_comm] at ht
    exact (ENNReal.ofReal_le_ofReal ht).trans_eq (ENNReal.ofReal_toReal hs)

end Inner.Saturation
end UniqueCFT.Entropy.Sweep
end
