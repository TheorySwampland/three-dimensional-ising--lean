module

public import UniqueCFT.Analysis.Rigidity.Approx.Product
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.Germ.Basic

/-! Evaluation of absolutely convergent complex series on the real
coordinate space. The coefficient sum can also be grouped into finite
homogeneous layers by total degree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Finset Metric
open scoped Topology

variable {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} {r C : ℝ} {x : σ → ℝ}

def level (σ : Type) [Fintype σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_eq n).toFinset

@[simp] theorem mem_level {d : σ →₀ ℕ} {n : ℕ} : d ∈ level σ n ↔ d.degree = n := by
  simp [level]

def eval (f : MvPowerSeries σ ℂ) (x : σ → ℝ) : ℂ :=
  ∑' d : σ →₀ ℕ, coeff d f * ∏ i, (x i : ℂ)^d i

theorem eval_C (c : ℂ) (x : σ → ℝ) : eval (MvPowerSeries.C c) x = c := by
  rw [eval,tsum_eq_single 0]
  · simp [coeff_zero_C]
  intro d hd
  rw [coeff_C_of_ne_zero hd,zero_mul]

theorem eval_zero (f : MvPowerSeries σ ℂ) : eval f 0 = constantCoeff f := by
  rw [eval,tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  intro d hd
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
  rw [Finsupp.zero_apply] at hi
  rw [prod_eq_zero (mem_univ i) (by simp [zero_pow hi]),mul_zero]

theorem group_sum {ι κ : Type*} {g : ι → ℂ} {a : ℂ} (hg : HasSum g a)
    (k : ι → κ) (S : κ → Finset ι) (h : ∀ j i, i ∈ S j ↔ k i = j) :
    HasSum (fun j => ∑ i ∈ S j, g i) a := by
  have he (j : κ) : k ⁻¹' ({j} : Set κ) = (S j : Set ι) := by
    ext i
    exact (h j i).symm
  have hw (j : κ) : (∑' i : k ⁻¹' ({j} : Set κ), g i) = ∑ i ∈ S j, g i := by
    rw [he j]
    exact Finset.tsum_subtype' (S j) g
  simpa only [hw] using hg.tsum_fiberwise k

theorem monomial_le (hx : ‖x‖ ≤ r) (d : σ →₀ ℕ) :
    ‖∏ i, (x i : ℂ)^d i‖ ≤ r^d.degree := by
  rw [norm_prod,Finsupp.degree_eq_sum,← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow,Complex.norm_real]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans hx) _

omit [Fintype σ] in
theorem Bound.summable (h : Bound f Finsupp.degree r C) (hr : 0 ≤ r) :
    Summable (fun d => ‖coeff d f‖ * r^d.degree) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) h

theorem Bound.sum_norm (h : Bound f Finsupp.degree r C) (hx : ‖x‖ ≤ r) :
    Summable (fun d => ‖coeff d f * ∏ i, (x i : ℂ)^d i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
    (h.summable ((norm_nonneg x).trans hx))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (monomial_le hx _) (norm_nonneg _)

theorem Conv.hasSum (h : Conv f) :
    ∀ᶠ x : σ → ℝ in 𝓝 0,
      HasSum (fun d : σ →₀ ℕ => coeff d f * ∏ i, (x i : ℂ)^d i) (eval f x) := by
  obtain ⟨r,hr,C,hb⟩ := h
  filter_upwards [closedBall_mem_nhds (0:σ → ℝ) hr] with x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact (Summable.of_norm (f := fun d : σ →₀ ℕ => coeff d f * ∏ i, (x i : ℂ)^d i)
    (hb.sum_norm hx)).hasSum

theorem Conv.homogeneous (h : Conv f) :
    ∀ᶠ x : σ → ℝ in 𝓝 0,
      HasSum (fun n => ∑ d ∈ level σ n, coeff d f * ∏ i, (x i : ℂ)^d i) (eval f x) :=
  h.hasSum.mono fun _ hx => group_sum hx Finsupp.degree (level σ) (fun _ _ => mem_level)

end UniqueCFT.Rigidity.Approx
end
