module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp second-order error controlled by a Lipschitz bend -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Set

variable {K : ℝ} {b c : ℝ → ℝ}

private theorem error_le (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (x y : ℝ) :
    c y - c x - 2*(y-x)*b x ≤ K*(y-x)^2 := by
  let f (t : ℝ) := K*(t-x)^2 + 2*(t-x)*b x - c t
  let g (t : ℝ) := 2*K*(t-x) + 2*b x - 2*b t
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hu := (hasDerivAt_id' t).sub_const x
    convert (((hu.pow 2).const_mul K).add ((hu.const_mul 2).mul_const (b x))).sub (hc t) using 1
    simp [g]
    ring
  have he : f x ≤ f y := by
    rcases le_total x y with h | h
    · have hm : MonotoneOn f (Ici x) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hl : x ≤ t := interior_subset ht
        have h' := (abs_le.mp (hb t x)).2
        rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h'
        unfold g
        linarith only [h']
      exact hm (mem_Ici.mpr le_rfl) h h
    · have hm : AntitoneOn f (Iic x) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic x)
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have hl : t ≤ x := interior_subset ht
        have h' := (abs_le.mp (hb t x)).1
        rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h'
        unfold g
        linarith only [h']
      exact hm h (mem_Iic.mpr le_rfl) h
  unfold f at he
  linarith only [he]

theorem quadratic_error (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (x y : ℝ) :
    |c y - c x - 2*(y-x)*b x| ≤ K*(y-x)^2 := by
  refine abs_le.mpr ⟨?_, error_le hc hb x y⟩
  have he := error_le (b := fun t => -b t) (c := fun t => -c t) (K := K)
    (fun t => by rw [mul_neg]; exact (hc t).neg)
    (fun t s => by rw [neg_sub_neg, abs_sub_comm]; exact hb t s) x y
  linarith only [he]

end UniqueCFT.Entropy.Pulse
end
