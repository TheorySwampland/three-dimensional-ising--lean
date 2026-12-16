module

public import UniqueCFT.Analysis.Rigidity.Approx.Evaluation
import Mathlib.Tactic.Ring

/-! Multiplication on the realized germs follows by grouping the
absolutely convergent product by the sum of its two multi-indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Finset Metric
open scoped Topology Classical

variable {σ : Type} [Fintype σ] {f g : MvPowerSeries σ ℂ}

theorem Conv.sum_norm (h : Conv f) :
    ∀ᶠ x : σ → ℝ in 𝓝 0, Summable
      (fun d : σ →₀ ℕ => ‖coeff d f * ∏ i, (x i : ℂ)^d i‖) := by
  obtain ⟨r,hr,C,hb⟩ := h
  filter_upwards [closedBall_mem_nhds (0:σ → ℝ) hr] with x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact hb.sum_norm hx

theorem Conv.eval_add (h : Conv f) (k : Conv g) :
    eval (f+g) =ᶠ[𝓝 0] eval f + eval g := by
  filter_upwards [h.hasSum,k.hasSum] with x hx hy
  simp only [eval,Pi.add_apply,map_add,add_mul]
  exact hx.summable.tsum_add hy.summable

theorem Conv.eval_mul (h : Conv f) (k : Conv g) :
    eval (f*g) =ᶠ[𝓝 0] eval f * eval g := by
  filter_upwards [h.hasSum,k.hasSum,h.sum_norm,k.sum_norm] with x hx hy hf hg
  let F (f : MvPowerSeries σ ℂ) (d : σ →₀ ℕ) := coeff d f * ∏ i, (x i : ℂ)^d i
  have hm : HasSum (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => F f p.1 * F g p.2) (eval f x*eval g x) :=
    hx.mul hy (summable_mul_of_summable_norm (f := F f) (g := F g) hf hg)
  have hn := group_sum hm (fun p => p.1+p.2) antidiagonal (fun _ _ => mem_antidiagonal)
  change (∑' d, F (f*g) d) = eval f x*eval g x
  refine (HasSum.congr_fun hn (g := F (f*g)) ?_).tsum_eq
  intro d
  simp only [F,coeff_mul,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp]
  simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
  ring

def realize (σ : Type) [Fintype σ] : convergent σ →+* Germ (𝓝 (0:σ → ℝ)) ℂ where
  toFun f := ↑(eval f.val)
  map_zero' := by
    have he : eval (0 : MvPowerSeries σ ℂ) = 0 := by ext x; simp [eval]
    exact (congrArg (fun f : (σ → ℝ) → ℂ => (↑f : Germ (𝓝 (0 : σ → ℝ)) ℂ)) he).trans Germ.coe_zero
  map_one' := by
    have he : eval (1 : MvPowerSeries σ ℂ) = 1 := by
      funext x
      simpa only [map_one,Pi.one_apply] using eval_C (1:ℂ) x
    exact (congrArg (fun f : (σ → ℝ) → ℂ => (↑f : Germ (𝓝 (0 : σ → ℝ)) ℂ)) he).trans Germ.coe_one
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.mpr (Conv.eval_add f.property g.property)
  map_mul' f g := by
    rw [← Germ.coe_mul]
    exact Germ.coe_eq.mpr (Conv.eval_mul f.property g.property)

theorem realize_eq (f : convergent σ) : realize σ f = ↑(eval f.val) := rfl

end UniqueCFT.Rigidity.Approx
end
