module

public import UniqueCFT.Entropy.Contact.Limit
public import UniqueCFT.Entropy.Loop.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite-arm cost along one logarithmic time sequence is controlled
by the lower limit of the shifted straight signal. No boundedness of that
sequence and no common minimizing subsequence are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Filter
open scoped Topology ENNReal
variable {S : Finset Site → ℝ} {b r u v : ℝ}

/-- The factor depends only on the physical radius and the shorter arm. -/
theorem StripEntropy.contact_le_log (h : StripEntropy S b) (t : ℝ)
    (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contact S (exp t*r) (exp t*u) (exp t*v) ≤ min u v / r * straightLog S (t+log r) := by
  have ht := exp_pos t
  have hc := (h.straightSweep (mul_pos ht hr)).contact_bounds _ _
    (mul_nonneg ht.le hu) (mul_nonneg ht.le hv)
  apply hc.2.trans_eq
  rw [← mul_min_of_nonneg _ _ ht.le,straightLog,exp_add,exp_log hr]
  field_simp

private theorem liminf_const_mul_le (a : ℝ≥0∞) (ha : a ≠ ⊤) (v : ℕ → ℝ≥0∞) :
    liminf (fun j => a * v j) atTop ≤ a * liminf v atTop := by
  by_cases hz : a = 0
  · simp [hz]
  have hm := ENNReal.liminf_mul_le (f := atTop) (u := fun _ : ℕ => a) (v := v)
    (Or.inl (by rwa [limsup_const])) (Or.inl (by rwa [limsup_const]))
  rwa [limsup_const] at hm

theorem StripEntropy.contactLimit_le_log (h : StripEntropy S b) (t : ℕ → ℝ)
    (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contactLimit S (fun j => exp (t j)) (fun _ => r) u v ≤
      ENNReal.ofReal (min u v / r) *
        liminf (fun j => ENNReal.ofReal (straightLog S (t j + log r))) atTop := by
  apply le_trans _ (liminf_const_mul_le _ ENNReal.ofReal_ne_top _)
  refine liminf_le_liminf ?_
  filter_upwards with j
  rw [← ENNReal.ofReal_mul (div_nonneg (le_min hu hv) hr.le)]
  exact ENNReal.ofReal_le_ofReal (h.contact_le_log (t j) hr hu hv)

end UniqueCFT.Entropy.Sweep
end
