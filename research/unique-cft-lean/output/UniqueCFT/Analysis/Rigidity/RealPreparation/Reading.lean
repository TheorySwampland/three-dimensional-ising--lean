module

public import UniqueCFT.Analysis.Rigidity.Approx.FromPoly
public import UniqueCFT.Analysis.Rigidity.Approx.Realize
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-! Separate the last coordinate in a convergent polynomial
realization. The lower coefficient functions are genuine analytic
germs on the real parameter space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open MvPowerSeries Filter Approx
open scoped Topology Classical

variable {σ : Type} [Fintype σ]
    {p : Polynomial (MvPowerSeries σ ℂ)} {n : ℕ}

theorem eval_series (hc : ∀ j, Conv (p.coeff j)) :
    ∀ᶠ x : Option σ → ℝ in 𝓝 0, eval (fromPoly p) x =
      ∑' j : ℕ, eval (p.coeff j) (x ∘ some) * (x none : ℂ)^j := by
  filter_upwards [(Conv.fromPoly hc).hasSum] with x hx
  let e : (ℕ × (σ →₀ ℕ)) ≃ (Option σ →₀ ℕ) := Finsupp.optionEquiv.symm
  have he := e.hasSum_iff.mpr hx
  rw [← he.tsum_eq,he.summable.tsum_prod]
  apply tsum_congr
  intro j
  rw [eval,← tsum_mul_right]
  apply tsum_congr
  intro d
  have hd : e (j,d) = d.optionElim j := rfl
  simp only [Function.comp_apply,hd,fromPoly_coeff,Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim,Fintype.prod_option,Finsupp.optionElim_apply_some]
  ring

theorem eval_polynomial (hc : ∀ j, Conv (p.coeff j)) (hp : p.Monic) (hn : p.natDegree = n) :
    ∀ᶠ x : Option σ → ℝ in 𝓝 0, eval (fromPoly p) x =
      (x none : ℂ)^n + ∑ j : Fin n, eval (p.coeff j.val) (x ∘ some) * (x none : ℂ)^j.val := by
  filter_upwards [eval_series hc] with x hx
  rw [hx,tsum_eq_sum (s := Finset.range (n+1))]
  · rw [Finset.sum_range_succ,add_comm _ (_ * _ ^ n)]
    have he : p.coeff n = 1 := hn ▸ hp.coeff_natDegree
    rw [he,← map_one (MvPowerSeries.C (σ := σ) (R := ℂ)),eval_C,one_mul]
    rw [← Fin.sum_univ_eq_sum_range]
  intro j hj
  have h : p.natDegree < j := by rw [hn]; exact Nat.lt_of_succ_le (not_lt.mp
    (mt Finset.mem_range.mpr hj))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,← map_zero (MvPowerSeries.C (σ := σ) (R := ℂ)),
    eval_C,zero_mul]

theorem axis_vanish {f : MvPowerSeries (Option σ) ℂ}
    (h : ∀ n, coeff (Finsupp.single none n) f = 0)
    (x : Option σ → ℝ) (hx : ∀ i, x (some i) = 0) : eval f x = 0 := by
  unfold eval
  refine (tsum_congr (g := fun _ : Option σ →₀ ℕ => (0:ℂ)) ?_).trans tsum_zero
  intro d
  by_cases hd : d.some = 0
  · have he : d = Finsupp.single none (d none) := by
      exact (Finsupp.optionElim_some d).symm.trans (by rw [hd,Finsupp.optionElim_zero])
    rw [he,h,zero_mul]
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
  have hn : d (some i) ≠ 0 := hi
  rw [Finset.prod_eq_zero (Finset.mem_univ (some i)) (by simp [hx,zero_pow hn]),mul_zero]

end UniqueCFT.Rigidity.RealPreparation
end
