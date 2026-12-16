module

public import UniqueCFT.Entropy.Loop.Corner.Mass
public import UniqueCFT.Entropy.Loop.Corner.Line
public import UniqueCFT.Entropy.Strip.Ceiling
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At zero radius the projected force equals the straight-edge mass
times the sine. The strip identities for two complementary angles
determine both projections and hence the force at every radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Inner.Polygon

variable {S : Finset Site → ℝ} {s β y : ℝ}

theorem Lo_projected (hf : Inner.FlipInvariant S) (hb : β ∈ Ioo 0 (π/2)) (hy : 0 < y) :
    rootCost S (left 0 β) (-point 0 β y) = Lo S β (y/sin β) := by
  have ha : β ∈ Ioo 0 π := ⟨hb.1,hb.2.trans (half_lt_self pi_pos)⟩
  have hh := (acute_sine hb).ne'
  rw [← sharp_eq_left ha,← Lo_slant hf]
  congr 1
  apply Complex.ext
  · simp only [point,Complex.neg_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero,neg_mul,neg_inj]
    apply mul_left_cancel₀ hh
    rw [abscissa_zero_radius ha hy,mul_left_comm,mul_div_cancel₀ _ hh]
  simp only [point,Complex.neg_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero,
    neg_mul,mul_div_cancel₀ _ hh]

theorem oneForce_zero (hf : Inner.FlipInvariant S) (hb : β ∈ Ioo 0 (π/2)) :
    oneForce S 0 β = sin β * mass S β := by
  have he := integral_comp_mul_right_Ioi (Lo S β) 0 (inv_pos.mpr (acute_sine hb))
  rw [inv_inv,zero_mul,smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Lo_projected hf hb hy,div_eq_mul_inv]

theorem projected_pair (hb : β ∈ Ioo 0 (π/2)) {A B D : ℝ}
    (h₁ : sin β * A + (1+sin β) * B = D)
    (h₂ : cos β * B + (1+cos β) * A = D) : sin β * A = D * (1-cos β) := by
  have hp : 0 < 1 + sin β + cos β :=
    add_pos (add_pos one_pos (acute_sine hb)) (acute_cosine hb)
  apply mul_left_cancel₀ hp.ne'
  linear_combination -sin β * cos β * h₁ + sin β * (1 + sin β) * h₂ +
    D * sin_sq_add_cos_sq β

theorem oneForce_of_pair (hf : Inner.FlipInvariant S)
    (hp : ∀ s, 0 ≤ s → ∀ β ∈ Ioo 0 (π/2),
      oneForce S s β + (1+sin β) * mass S (π/2-β) = stripCeiling S / 2)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    oneForce S s β = stripCeiling S / 2 * (1-cos β) := by
  have hc : π/2 - β ∈ Ioo 0 (π/2) := ⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
  have h₁ := hp 0 le_rfl β hb
  have h₂ := hp 0 le_rfl _ hc
  rw [oneForce_zero hf hb] at h₁
  rw [oneForce_zero hf hc,sin_pi_div_two_sub,sub_sub_cancel] at h₂
  rw [← projected_pair hb h₁ h₂]
  exact add_right_cancel ((hp s hs β hb).trans h₁.symm)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
