module

public import UniqueCFT.Entropy.Loop.Corner.LowerBound
public import UniqueCFT.Entropy.Loop.Corner.Strip
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith

/-! Along the vertical end of a half-infinite strip the two half-edges
are congruent. As the width grows the upper half converges to the
vertical ray of the infinite right angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Metric Filter
open scoped Topology ComplexConjugate

variable {S : Finset Site → ℝ} {M H y K : ℝ}

def flatRead (S : Finset Site → ℝ) (H y : ℝ) :=
  rootCost S (front H 0) (Complex.mk 0 (-y))

theorem untied_flat (H : ℝ) : UntiedFront H 0 := by
  filter_upwards with y
  filter_upwards [ae_avoid_line (Complex.mk 0 (-y)) 1 0 0 (.inl one_ne_zero)] with a ha i hi
  dsimp only [Pi.zero_apply]
  intro _
  simpa using ha i hi

theorem measurable_flatRead (S : Finset Site → ℝ) (H : ℝ) : Measurable (flatRead S H) := by
  unfold flatRead
  simpa only [Pi.zero_apply,neg_zero] using measurable_front_cost S H
    (show Measurable (0 : ℝ → ℝ) from measurable_const)

theorem flatRead_reflect (hf : Inner.FlipInvariant S) (H y : ℝ) :
    flatRead S H (H-y) = flatRead S H y := by
  let d := Complex.mk 0 (-H)
  let A := (fun w => w+d) ⁻¹' front H 0
  have he (w : ℂ) : ((1:Circle) : ℂ) * conj w ∈ A ↔ w ∈ front H 0 := by
    simp only [A,mem_preimage,d,Circle.coe_one,one_mul,front,mem_ofPred_eq,Complex.add_im,
      Complex.add_re,Complex.conj_im,Complex.conj_re,Pi.zero_apply,add_zero,mem_Ioo]
    apply and_congr_left
    intro _
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have hr := rootCost_reflect hf 1 he (Complex.mk 0 (-y))
  have ht := inside_translate (A := A) (B := front H 0) S d (fun _ => Iff.rfl)
    (((1:Circle) : ℂ) * conj (Complex.mk 0 (-y)))
  have hz : ((1:Circle) : ℂ) * conj (Complex.mk 0 (-y)) + d = Complex.mk 0 (-(H-y)) := by
    apply Complex.ext
    · simp [d]
    · simp [d]; linarith
  rw [hz] at ht
  exact ht.trans hr

theorem flatRead_half (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hy : y ≤ H/2) : |flatRead S H y| ≤ pressure S (Step.halfDisk y) 0 := by
  apply lower_half_abs hs hm he (measurable_front (f := 0) H measurable_const) (Circle.exp (π/2))
  · rintro w ⟨hw,hw'⟩
    have hi : w.im < 0 := hw'
    rw [mem_ball,dist_zero_right] at hw
    have hx := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)
    simp only [front,mem_ofPred_eq,rotation_apply,Circle.coe_exp,Complex.mul_re,
      Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      cos_pi_div_two,sin_pi_div_two,Complex.add_re,Complex.add_im,Pi.zero_apply,mem_Ioo]
    exact ⟨⟨by linarith only [hx.2],by linarith only [hx.1,hy]⟩,by linarith only [hi]⟩
  rintro w ⟨_,hw'⟩ hw
  have hi : w.im < 0 := hw'
  have hx := hw.2
  simp only [rotation_apply,Circle.coe_neg,neg_mul,Circle.coe_exp,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_pi_div_two,sin_pi_div_two,
    Complex.neg_re,Complex.add_re,Pi.zero_apply] at hx
  linarith only [hi,hx]

theorem flatRead_limit (hs : Submodular S) (hm : SiteBound S M) (hf : Inner.FlipInvariant S)
    (y : ℝ) : Tendsto (fun H => flatRead S H y) atTop (𝓝 (Lo S (π/2) y)) := by
  rw [← Lo_vertical hf]
  refine tendsto_inside (B := sharp (π/2)) (K := fun H => front H 0)
    hs hm (fun H => measurable_front H measurable_const) (.of_forall fun H z hz => ?_) ?_ _
  · rw [mem_right_angle]
    simpa only [front,mem_ofPred_eq,mem_Ioo,Pi.zero_apply,neg_zero,neg_pos] using
      And.intro hz.1.1 hz.2
  intro z hz
  rw [mem_right_angle] at hz
  filter_upwards [eventually_gt_atTop (-z.im)] with H hH
  exact ⟨⟨neg_pos.mpr hz.1,hH⟩,by simpa using hz.2⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
