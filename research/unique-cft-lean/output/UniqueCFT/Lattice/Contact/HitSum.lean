module

public import UniqueCFT.Lattice.Contact.Definition
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! From a quadratic estimate for individual observation directions
to a linear estimate over all receiving vertices. Each receiving vertex
needs one sufficiently strong direction. Extra directions are harmless. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit UniqueCFT.Contact

variable {ι V : Type*} [Fintype ι] {r : ι → V} {U : Finset V} {F : V → ℝ}
    {d : ι → ℝ} {δ A L : ℝ} {K s : ℕ} {ν : CriticalState}

private theorem sq_sum_cover (hd : ∀ i, 0 ≤ d i)
    (hp : (∑ i, d i * F (r i)^2) ≤ L^2 / 4)
    (hδ : 0 < δ) (hs : 0 < s)
    (hc : ∀ v ∈ U, ∃ i, r i = v ∧ δ ≤ (s : ℝ)^3 * density ν s * d i) :
    (∑ v ∈ U, F v ^ 2) ≤ (s : ℝ)^3 * density ν s / δ * (L^2 / 4) := by
  have hq := density_pos ν hs
  choose j hj hδ' using (fun v : ↥U => hc v.val v.property)
  have hinj : Function.Injective j := by
    intro v w he
    exact Subtype.ext ((hj v).symm.trans ((congrArg r he).trans (hj w)))
  have ha : (∑ v ∈ U, F v ^ 2) = ∑ v : ↥U, F v.val ^ 2 :=
    (Finset.sum_attach U (fun v => F v ^ 2)).symm
  rw [ha, div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm _ δ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn j hinj.injOn (Finset.subset_univ _) ?_ ?_
  · intro v _
    rw [hj v, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hδ' v) (sq_nonneg _)
  · intro i _ _
    exact mul_nonneg (by positivity) (mul_nonneg (hd i) (sq_nonneg _))

/-- The factor from the number of receivers is precisely the square
root of their volume in units of the patch scale. -/
theorem sum_cover_le (hd : ∀ i, 0 ≤ d i)
    (hp : (∑ i, d i * F (r i)^2) ≤ L^2 / 4)
    (hs : 0 < s) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hcard : (U.card : ℝ) ≤ A * (K : ℝ)^3 * (s : ℝ)^3)
    (hc : ∀ v ∈ U, ∃ i, r i = v ∧ δ ≤ (s : ℝ)^3 * density ν s * d i) :
    (∑ v ∈ U, F v / volumeScale ν s) ≤
      Real.sqrt (A / δ) * |L| / 2 * (K : ℝ)^(3 / 2 : ℝ) := by
  have hq := density_pos ν hs
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have h₂ := sq_sum_cover hd hp hδ hs hc
  have hsq : (∑ v ∈ U, F v)^2 ≤ (U.card : ℝ) * ∑ v ∈ U, F v ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h₃ := hsq.trans (mul_le_mul hcard h₂
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← Finset.sum_div]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow]
  refine (div_le_div_of_nonneg_right h₃ (sq_nonneg _)).trans_eq ?_
  have ht : ((K : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (K : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [volumeScale, mul_pow, Real.sq_sqrt hq.le, mul_pow, ht, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), sq_abs]
  field_simp
  ring

end UniqueCFT.Erasure
end
