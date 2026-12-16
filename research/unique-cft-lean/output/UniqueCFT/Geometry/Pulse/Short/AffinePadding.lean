module

public import UniqueCFT.Geometry.Pulse.Short.AffineRemote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed number of opening widths suffices for the horizontal
clearance of all scaled profiles with a common linear growth bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge

theorem affine_padding (γ M : ℝ) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ P : ℝ, 4 ≤ P ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ {g : Profile},
      (∃ L : ℝ, 0 ≤ L ∧ Slope g L) →
      (∀ y, |y| ≤ P*w → g y = 0) →
      (∀ y, |g y| ≤ (w/γ)*(M*(1+|y|))) → AffineRemote w g := by
  let A := M/γ
  have ha : 0 ≤ A := div_nonneg hM hγ.le
  let P := 4 + 16*A
  have hp : 4 ≤ P := le_add_of_nonneg_right (by positivity)
  refine ⟨P,hp,fun {w} hw hw' {g} hs hf hb => ⟨hw,hs,?_,?_⟩⟩
  · intro x hx
    exact hf _ (hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) hw.le))
  intro z h₁ h₂ x hx
  have ht : P*w < |x| := lt_of_not_ge fun hl => hx (hf _ hl)
  have hu : 4*w < |x| := (mul_le_mul_of_nonneg_right hp hw.le).trans_lt ht
  have hn : 0 < |x| := (by positivity : 0 < 4*w).trans hu
  have hd : |x|/2 ≤ |z.re-x| := by
    rw [abs_sub_comm]
    linarith only [abs_sub_abs_le_abs_sub x z.re,h₁,hu]
  have hq := pow_le_pow_left₀ (half_pos hn).le hd 2
  rw [sq_abs (z.re-x)] at hq
  have hx' : A*w < |x|/16 := by unfold P at ht; linarith only [ht,hw]
  have hy : w*(1+|x|) ≤ 2*|x| := by
    linarith only [hw,hu,mul_le_of_le_one_left hn.le hw']
  have he : z.im*g x < (|x|/2)^2 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    refine (mul_le_mul h₂ (hb x) (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [show 2*w*((w/γ)*(M*(1+|x|))) = 2*(A*w)*(w*(1+|x|)) by unfold A; ring]
    linarith only [mul_lt_mul_of_pos_right hx' (show 0 < w*(1+|x|) by positivity),
      mul_le_mul_of_nonneg_left hy hn.le]
  simp only [spacelike,plane,sub_zero]
  linarith only [he,hq,sq_nonneg z.im]

end UniqueCFT.Geometry.Pulse.Short
end
