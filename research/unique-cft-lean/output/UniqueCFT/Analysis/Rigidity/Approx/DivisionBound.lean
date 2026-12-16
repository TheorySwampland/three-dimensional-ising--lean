module

public import UniqueCFT.Analysis.Rigidity.Approx.Weight
public import UniqueCFT.Analysis.Rigidity.Approx.Prefix
public import UniqueCFT.Analysis.Rigidity.Approx.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A priori estimate for an entirely formal quotient. A prefix of
the product with the error uses no coefficient of the quotient
outside the corresponding weight ball. Its contribution is absorbed
uniformly before passing to arbitrary finite sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped Classical

variable {σ : Type} {r A B : ℝ} {c : ℂ} {n m : ℕ}

private theorem prefix_absorb {f q e : MvPowerSeries σ ℂ} {w : (σ →₀ ℕ) →+ ℕ}
    {j : σ →₀ ℕ} {s : Finset (σ →₀ ℕ)}
    (hj : w j = n) (hlo : ∀ i, w i ≤ m → i ∈ s) (hhi : ∀ i ∈ s, w i ≤ m)
    (hr : 0 < r) (hc : c ≠ 0) (hf : Bound f w r A) (he : Bound e w r B)
    (hs : B ≤ ‖c‖*r^n/2) (hvan : ∀ i, w i < n → coeff i e = 0)
    (hid : ∀ i, coeff (i+j) f = c*coeff i q + coeff (i+j) (q*e)) :
    (∑ i ∈ s, ‖coeff i q‖*r^w i) ≤ 2*A/(‖c‖*r^n) := by
  let S := ∑ i ∈ s, ‖coeff i q‖*r^w i
  have ht : 0 ≤ S := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hq := (prefix_bound (w := w) hr.le q s).mul he hr.le
  have hb : S*(‖c‖*r^n) ≤ A + S*B := by
    refine le_trans ?_ (add_le_add (hf.translate j s) (hq.translate j s))
    unfold S
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hv : w (i+j) ≤ m+n := by rw [map_add,hj]; exact Nat.add_le_add_right (hhi _ hi) _
    rw [prefix_mul hlo hvan hv,← add_mul]
    have hu : ‖coeff i q‖*r^w i*(‖c‖*r^n) = ‖c*coeff i q‖*r^w (i+j) := by
      rw [map_add,hj,pow_add,norm_mul]
      ring
    rw [hu]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    have hn := norm_sub_le (coeff (i+j) f) (coeff (i+j) (q*e))
    rw [hid,add_sub_cancel_right] at hn
    rwa [hid]
  have hp : 0 < ‖c‖*r^n := mul_pos (norm_pos_iff.mpr hc) (pow_pos hr _)
  apply (le_div_iff₀ hp).mpr
  change S*(‖c‖*r^n) ≤ 2*A
  linarith only [hb,mul_le_mul_of_nonneg_left hs ht]

theorem Bound.division [Finite σ] {f q e : MvPowerSeries (Option σ) ℂ}
    (hr : 0 < r) (hc : c ≠ 0) (hf : Bound f (weight n) r A) (he : Bound e (weight n) r B)
    (hs : B ≤ ‖c‖*r^n/2) (hvan : ∀ i, weight n i < n → coeff i e = 0)
    (hid : ∀ i, coeff (i+Finsupp.single none n) f =
      c*coeff i q + coeff (i+Finsupp.single none n) (q*e)) :
    Bound q (weight n) r (2*A/(‖c‖*r^n)) := by
  intro t
  let m := t.sup (weight n)
  let s := (weight_ball σ n m).toFinset
  have hlo (i) (hi : weight n i ≤ m) : i ∈ s := ((weight_ball σ n m).mem_toFinset).mpr hi
  have hhi (i) (hi : i ∈ s) : weight n i ≤ m := ((weight_ball σ n m).mem_toFinset).mp hi
  have ht : t ⊆ s := fun i hi => hlo i (le_sup (f := weight n) hi)
  exact (sum_le_sum_of_subset_of_nonneg ht fun i _ _ => mul_nonneg
    (norm_nonneg (coeff i q)) (pow_nonneg hr.le (weight n i))).trans
      (prefix_absorb (weight_single n) hlo hhi hr hc hf he hs hvan hid)

end UniqueCFT.Rigidity.Approx
end
