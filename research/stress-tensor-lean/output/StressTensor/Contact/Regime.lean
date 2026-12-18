module

public import StressTensor.Contact.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a cutoff small enough to pay the cell normalization in the
overlap estimate, keeping both strict margins in the affine comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open QFTModel.Ising3D
open StressTensor.Unit (Regime)

variable {ν : CriticalState} {l ω δ τ θ η κ : ℝ}

structure Margin (o : Origin ν) (ω δ θ : ℝ) : Prop where
  positive : 0 < θ
  gain : θ < o.exponent
  gap : θ ≤ δ
  cutoff : ω * (3 + θ) ≤ θ

theorem exists_regime (o : Origin ν) (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ l ω τ θ : ℝ, Regime l ω δ τ ∧ Margin o ω δ θ ∧
      ω < δ / (2 * (3 + δ)) ∧ τ < l * η ∧ τ < (1 - l) * κ - 4 * l := by
  let θ := min δ (o.exponent / 2)
  have hp := o.exponent_pos
  have ht : 0 < θ := lt_min hδ (half_pos hp)
  have hd : θ ≤ δ := min_le_left _ _
  have hx : θ < o.exponent := (min_le_right _ _).trans_lt (half_lt_self hp)
  obtain ⟨l,ω,τ,hr,hw,h₁,h₂⟩ := Unit.exists_regime ht hκ hη
  have he : θ - ω * (3 + θ) ≤ δ - ω * (3 + δ) := by
    have := mul_nonneg (sub_nonneg.mpr hr.cutoff_lt_one.le) (sub_nonneg.mpr hd)
    linarith only [this]
  have hw' : ω < δ / (2 * (3 + δ)) := by
    refine hw.trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    linarith only [hd]
  exact ⟨l,ω,τ,θ,⟨hr.width_pos,hr.width_lt_one,hr.cutoff_pos,hr.cutoff_lt_one,hδ,
    hr.margin.trans_le he,hr.power,
    hr.power_lt.trans_le (mul_le_mul_of_nonneg_left he hr.width_pos.le)⟩,
    ⟨ht,hx,hd,(sub_pos.mp hr.margin).le⟩,hw',h₁,h₂⟩

end StressTensor.Contact
end
