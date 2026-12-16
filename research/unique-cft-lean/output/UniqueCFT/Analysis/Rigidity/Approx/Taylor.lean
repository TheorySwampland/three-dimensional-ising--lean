module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.Ring

/-! The real Taylor series in fixed coordinates. Coefficients of a
multi-index are obtained by summing the multilinear terms over all
ordered words with that multiplicity. This convention works over
arbitrary real coefficient algebras, including finite local rings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset

variable {σ : Type} {n : ℕ}

def counts (w : Fin n → σ) : σ →₀ ℕ := ∑ i, Finsupp.single (w i) 1

@[simp] theorem degree_counts (w : Fin n → σ) : (counts w).degree = n := by
  simp [counts,map_sum,Finsupp.degree_single]

variable [Fintype σ] [DecidableEq σ]

def series (f : (σ → ℝ) → ℝ) : FormalMultilinearSeries ℝ (σ → ℝ) ℝ :=
  fun n => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0

def letter (w : Fin n → σ) (i : Fin n) : σ → ℝ := Pi.single (w i) 1

def taylor (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ) : MvPowerSeries σ ℝ :=
  fun d => ∑ w : Fin d.degree → σ with counts w = d, P _ (letter w)

theorem coeff_taylor (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ)
    {d : σ →₀ ℕ} (hd : d.degree = n) :
    coeff d (taylor P) = ∑ w : Fin n → σ with counts w = d, P n (letter w) := by
  subst n
  rfl

theorem series_letter (f : (σ → ℝ) → ℝ) (w : Fin n → σ) :
    series f n (letter w) =
      iteratedFDeriv ℝ n f 0 (fun i => Pi.single (w i) 1) / n.factorial := by
  rw [series,smul_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem constantCoeff_taylor_series (f : (σ → ℝ) → ℝ) :
    constantCoeff (taylor (series f)) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_taylor _ (map_zero Finsupp.degree)]
  simp [series,counts,iteratedFDeriv_zero_apply]

theorem prod_counts {R : Type*} [CommMonoid R] (x : σ → R) (w : Fin n → σ) :
    ∏ i : σ, x i ^ counts w i = ∏ j, x (w j) := by
  simp only [counts,Finsupp.finsetSum_apply]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => by simp [Finsupp.single_apply]

theorem sum_taylor {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ) (x : σ → R)
    (s : Finset (σ →₀ ℕ)) (hs : ∀ d, d ∈ s ↔ d.degree = n) :
    (∑ d ∈ s, algebraMap ℝ R (coeff d (taylor P)) * ∏ i, x i ^ d i) =
      ∑ w : Fin n → σ, algebraMap ℝ R (P n (letter w)) * ∏ j, x (w j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := s) (g := counts)
    (fun (w : Fin n → σ) _ => (hs _).mpr (degree_counts w))]
  refine sum_congr rfl fun d hd => ?_
  rw [coeff_taylor _ ((hs _).mp hd),map_sum,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [← (mem_filter.mp hw).2,prod_counts]

end UniqueCFT.Rigidity.Approx
end
