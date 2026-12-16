module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! For a finite set of output coefficients a single finite set of
input monomials suffices. Bound the sum over this common set after
exchanging the finite sums. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries
open scoped Classical

variable {σ τ : Type} {f : MvPowerSeries σ ℂ} {b : σ → MvPowerSeries τ ℂ}
    {w : (τ →₀ ℕ) →+ ℕ} {r s C : ℝ}

theorem subst_coefficients (f : MvPowerSeries σ ℂ) (ha : HasSubst b)
    (t : Finset (τ →₀ ℕ)) :
    ∃ u : Finset (σ →₀ ℕ), ∀ e ∈ t, coeff e (MvPowerSeries.subst b f) =
      ∑ d ∈ u, coeff d f * coeff e (d.prod fun i n => (b i)^n) := by
  let u (e : τ →₀ ℕ) := (coeff_subst_finite ha f e).toFinset
  refine ⟨t.biUnion u,fun e he => ?_⟩
  rw [coeff_subst ha f e,finsum_eq_sum_of_support_subset (s := t.biUnion u)]
  · simp only [smul_eq_mul]
  intro d hd
  exact Finset.mem_biUnion.mpr ⟨e,he,(Set.Finite.mem_toFinset _).mpr hd⟩

theorem Bound.subst_of_products (h : Bound f Finsupp.degree r C) (ha : HasSubst b)
    (hp : ∀ d : σ →₀ ℕ, Bound (d.prod fun i n => (b i)^n) w s (r^d.degree))
    (hs : 0 ≤ s) : Bound (MvPowerSeries.subst b f) w s C := by
  intro t
  obtain ⟨u,hu⟩ := subst_coefficients f ha t
  calc
    _ ≤ ∑ e ∈ t, ∑ d ∈ u, ‖coeff d f‖ * (‖coeff e (d.prod fun i n => (b i)^n)‖ * s^w e) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [hu e he]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hs _)).trans_eq ?_
      simp only [Finset.sum_mul,norm_mul,mul_assoc]
    _ ≤ C := by
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum ?_) (h u)
      intro d _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hp d t) (norm_nonneg _)

end UniqueCFT.Rigidity.Approx
end
