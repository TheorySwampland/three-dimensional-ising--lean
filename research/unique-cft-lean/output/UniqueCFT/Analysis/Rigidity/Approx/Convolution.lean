module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All antidiagonals contributing to a finite set of coefficients
are disjoint. Enclosing their union in the product of its projections
gives the multiplicative estimate without an infinite rearrangement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped Classical

variable {σ : Type} {f g : MvPowerSeries σ ℂ}
    {w : (σ →₀ ℕ) →+ ℕ} {r C D : ℝ}

theorem Bound.mul (h : Bound f w r C) (k : Bound g w r D) (hr : 0 ≤ r) :
    Bound (f*g) w r (C*D) := by
  intro t
  let P := t.biUnion antidiagonal
  let A := P.image Prod.fst
  let B := P.image Prod.snd
  let F (i : σ →₀ ℕ) := ‖coeff i f‖ * r^w i
  let G (i : σ →₀ ℕ) := ‖coeff i g‖ * r^w i
  have ha (i) : 0 ≤ F i := mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have hb (i) : 0 ≤ G i := mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have hu : Set.PairwiseDisjoint (t : Set (σ →₀ ℕ)) antidiagonal := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij
      ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have hp : P ⊆ A ×ˢ B := fun _ hz => mem_product.mpr
    ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z ∈ P, F z.1 * G z.2 := by
      rw [show P = t.biUnion antidiagonal from rfl,sum_biUnion hu]
      apply sum_le_sum
      intro i _
      rw [coeff_mul]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans_eq ?_
      rw [sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [norm_mul,← mem_antidiagonal.mp hz,map_add,pow_add]
      unfold F G
      ring
    _ ≤ ∑ z ∈ A ×ˢ B, F z.1 * G z.2 := sum_le_sum_of_subset_of_nonneg hp
      (fun z _ _ => mul_nonneg (ha z.1) (hb z.2))
    _ = (∑ i ∈ A, F i)*(∑ j ∈ B, G j) := by
      rw [sum_product,sum_mul]
      exact sum_congr rfl fun i _ => (Finset.mul_sum B G (F i)).symm
    _ ≤ C*D := mul_le_mul (h A) (k B) (sum_nonneg fun j _ => hb j) h.nonneg

end UniqueCFT.Rigidity.Approx
end
