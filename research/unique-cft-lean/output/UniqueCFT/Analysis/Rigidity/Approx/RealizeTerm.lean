module

public import UniqueCFT.Analysis.Rigidity.Approx.Product
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! A monomial is the diagonal value of a multilinear form of norm
at most one. We label its slots by the individual occurrences of
coordinates, without choosing a permutation convention. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped Topology

variable {σ : Type} [Fintype σ] {n : ℕ}

def slots (d : σ →₀ ℕ) (h : d.degree = n) : Fin n ≃ (Σ i, Fin (d i)) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,← h,Finsupp.degree_eq_sum])

def realCoordinate (i : σ) : (σ → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def unitTerm (d : σ →₀ ℕ) (h : d.degree = n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => σ → ℝ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
    (fun j => realCoordinate (slots d h j).1)

theorem unitTerm_apply (d : σ →₀ ℕ) (h : d.degree = n) (x : Fin n → σ → ℝ) :
    unitTerm d h x = ∏ j, (x j (slots d h j).1 : ℂ) := by
  rw [unitTerm,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  rfl

theorem unitTerm_diag (d : σ →₀ ℕ) (h : d.degree = n) (x : σ → ℝ) :
    unitTerm d h (fun _ => x) = ∏ i, (x i : ℂ)^d i := by
  rw [unitTerm_apply]
  refine ((slots d h).prod_comp (fun j => (x j.1 : ℂ))).trans ?_
  rw [Fintype.prod_sigma]
  simp

theorem unitTerm_norm (d : σ →₀ ℕ) (h : d.degree = n) : ‖unitTerm d h‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro x
  rw [unitTerm_apply,norm_prod,one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
    (Complex.norm_real _).trans_le (norm_le_pi_norm (x j) _)

end UniqueCFT.Rigidity.Approx
end
