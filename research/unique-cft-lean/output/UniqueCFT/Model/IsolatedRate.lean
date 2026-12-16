module

public import UniqueCFT.Model.IsolatedRadius
public import UniqueCFT.Lattice.Isolated.Rate
import Mathlib.Tactic.Linarith

/-!
# A real bound from the lower logarithmic envelope

The small-radius singular factor is kept outside the lower limit.
The strip contribution only needs the fixed inverse-width estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy.Sweep QFTModel.Ising3D Filter Set Real
open scoped ENNReal Topology

variable {ν : CriticalState} {t : ℕ → ℝ} {C L R e z : ℝ}

/-- The same strip estimate is used for every mark, radius and mesh. -/
def StripConstant (ν : CriticalState) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {N : ℕ → ℝ}, Tendsto N atTop atTop →
    ∀ {R e : ℝ}, 0 < e → e < R → ∀ᶠ n in atTop,
      N n * stripGap (planeEntropy ν) (2*(N n*R)-N n*e) ≤ C/R

theorem exists_strip_constant (ν : CriticalState) : ∃ C, StripConstant ν C :=
  exists_strip_bound ν

theorem StripConstant.rate (hc : StripConstant ν C) (ht : Tendsto t atTop atTop)
    (hL : 0 < L) (he : 0 < e) (hr : e < R)
    (hf : contactEnvelope ν t (log R) ≠ ⊤)
    (hz : ∀ᶠ n in atTop, z < (exp (t n)*L) *
      (contactRate (planeEntropy ν) (exp (t n)*R) +
        stripGap (planeEntropy ν) (2*(exp (t n)*R)-exp (t n)*e))) :
    z ≤ L * radiusFee ν t C R := by
  have hR := he.trans hr
  have h : ENNReal.ofReal (z*R/L - C) ≤ contactEnvelope ν t (log R) := by
    unfold contactEnvelope
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hz,hc.2 (tendsto_exp_atTop.comp ht) he hr] with n hn hs
    apply ENNReal.ofReal_le_ofReal
    rw [straightLog,exp_add,exp_log hR,sub_le_iff_le_add,div_le_iff₀ hL]
    simp only [Function.comp_apply] at hs
    have hs' := (le_div_iff₀ hR).mp hs
    linarith only [mul_le_mul_of_nonneg_right hs' hL.le,mul_lt_mul_of_pos_right hn hR]
  have h' := (ENNReal.ofReal_le_iff_le_toReal hf).mp h
  rw [radiusFee,envelopeCost,← mul_div_assoc,le_div_iff₀ hR]
  rw [sub_le_iff_le_add,div_le_iff₀ hL,mul_comm _ L] at h'
  exact h'

end UniqueCFT.Isolated
end
