module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Uniform errors for magnetic products

The first estimate will be used twice. Restoring a pair of marginal
normalizations and then forming a minor both cost a bounded multiple
of the entrywise error.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {δ M N x y z w a b c d : ℝ}

theorem abs_product_le_square (ha : |a| ≤ M) (hb : |b| ≤ M) : |a*b| ≤ M^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem product_error (hd : δ ≤ 1) (ha : |a| ≤ M) (hb : |b| ≤ N)
    (hx : |x-a| ≤ δ) (hy : |y-b| ≤ δ) : |x*y - a*b| ≤ δ * (M + N + 1) := by
  have hδ := (abs_nonneg _).trans hx
  have hy' : |y| ≤ N + 1 := by
    have h := (abs_add_le (y-b) b).trans (add_le_add (hy.trans hd) hb)
    rwa [sub_add_cancel,add_comm (1:ℝ)] at h
  rw [show x*y-a*b = (x-a)*y+(y-b)*a by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hx hy' (abs_nonneg _) hδ)
    (mul_le_mul hy ha (abs_nonneg _) hδ)).trans_eq (by ring)

theorem minor_of_outer_product (hδ : δ ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hx : |x-a*c| ≤ δ) (hy : |y-a*d| ≤ δ) (hz : |z-b*c| ≤ δ) (hw : |w-b*d| ≤ δ) :
    |x*w - y*z| ≤ δ * (4*M^2 + 2) := by
  have h₁ := product_error hδ (abs_product_le_square ha hc) (abs_product_le_square hb hd) hx hw
  have h₂ := product_error hδ (abs_product_le_square ha hd) (abs_product_le_square hb hc) hy hz
  rw [show x*w - y*z = (x*w-a*c*(b*d)) - (y*z-a*d*(b*c)) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end UniqueCFT.Mixing
end
