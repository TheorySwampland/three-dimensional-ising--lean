module

public import UniqueCFT.Analysis.Rigidity.Approx.TaylorBound
public import UniqueCFT.Analysis.Rigidity.Approx.Evaluation

/-! Summing the real coordinate series inside the complex convergent
ring gives the original analytic germ. First identify every homogeneous
level, then take the common sum on the real neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Finset
open scoped Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ)

theorem diagonal_words (n : ℕ) (x : σ → ℝ) :
    P n (fun _ => x) = ∑ w : Fin n → σ, P n (letter w) * ∏ i, x (w i) := by
  let e (j : σ) : σ → ℝ := Pi.single j 1
  have hx : (∑ j, x j • e j) = x := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  have he := (P n).map_sum (α := fun _ => σ) (fun _ j => x j • e j)
  simp only [hx] at he
  rw [he]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(P n).map_smul_univ (fun i => x (w i)) (fun i => e (w i)),smul_eq_mul,mul_comm]
  rfl

theorem diagonal_level (n : ℕ) (x : σ → ℝ) :
    (∑ d ∈ level σ n, coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor P)) *
      ∏ i, (x i : ℂ)^d i) = (P n (fun _ => x) : ℂ) := by
  simp only [coeff_map]
  rw [sum_taylor P (fun i => (x i : ℂ)) _ (fun _ => mem_level (n := n)),
    diagonal_words,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Complex.ofReal_mul,Complex.ofReal_prod]
    rfl

theorem eval_taylor (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x : σ → ℝ in 𝓝 0,
      eval (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor (series f))) x = (f x : ℂ) := by
  filter_upwards [(conv_taylor hf).homogeneous,(at_series hf).eventually_hasSum] with x hx he
  rw [zero_add] at he
  simp only [diagonal_level] at hx
  exact hx.unique (Complex.hasSum_ofReal.mpr he)

theorem real_taylor (d : σ →₀ ℕ) :
    (coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor P))).im = 0 := by
  rw [coeff_map]
  rfl

end UniqueCFT.Rigidity.Approx
end
