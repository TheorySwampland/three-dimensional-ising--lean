module

public import UniqueCFT.Entropy.Isolated.FiniteBound
import Mathlib.Tactic.Linarith

/-! A fee at one radius need only cover short intervals. The relative
length of the aperture in the pressure comparison never exceeds eight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Pulse PulseWord.Algebra Geometry.Pulse
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {g : ℕ → ℝ → ℝ} {R Z : ℝ}

def FixedBoundAt (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (Z R : ℝ) : Prop :=
  ∀ {L m e : ℝ}, 0 < m → 2*m < L → 0 < e → e < R → 2*R*e < m^2 → L ≤ 8*R →
    chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
      (M (shallowWindow L m e)) ≤ ENNReal.ofReal (17*Z)

theorem FiniteBoundAt.fixed (h : FiniteBoundAt Ω M g R 0)
    (hz : 0 ≤ Z) (hb : finiteSeries g R 0 ≤ Z) : FixedBoundAt Ω M Z R := by
  intro L m e hm hl he hr hx hL
  have hp := he.trans hr
  have hi : 0 < L := (mul_pos two_pos hm).trans hl
  refine (h hm hl he hr hx).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [pow_zero, one_mul]
  have hu : 2*L/R ≤ 16 := (div_le_iff₀ hp).mpr (by linarith only [hL])
  exact (mul_le_mul_of_nonneg_left hb
    (add_nonneg zero_le_one (div_nonneg (mul_pos two_pos hi).le hp.le))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hu]) hz)

end UniqueCFT.Entropy.Isolated
end
