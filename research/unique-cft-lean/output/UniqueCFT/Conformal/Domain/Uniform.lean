module

public import UniqueCFT.Conformal.Domain.Resolution

/-! Uniform tails turn ordinary convergence into modular graph convergence.
This is used both for translations of a smoothed vector and for removing
a small imaginary-time regulator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Resolution

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : ModularAction E} (P : Resolution M)

theorem dist_low_derivative (n : ℕ) (x y : E) :
    dist (M.J (P.low n x)) (M.J (P.low n y)) ≤ (16 : ℝ)^n * dist x y := by
  have he : M.J (P.low n (x - y)) = M.J (P.low n x) - M.J (P.low n y) := by
    apply P.generator
    simp only [map_sub]
    exact HasDerivAt.fun_sub (P.smooth n x) (P.smooth n y)
  rw [dist_eq_norm, dist_eq_norm, ← he]
  exact P.bound _ _

variable {P} {ι : Type*} {l : Filter ι} [l.NeBot]
variable {x : ι → E} {y : E} {A : ℝ}

theorem tail_of_tendsto (hx : Tendsto x l (𝓝 y))
    (ht : ∀ᶠ i in l, P.Tail A (x i)) : P.Tail A y := by
  intro n
  exact le_of_tendsto (((P.high n).continuous.tendsto y).comp hx).norm
    (ht.mono fun _ h => h n)

variable [CompleteSpace E]

/-- A common tail constant works on an arbitrary convergent family. -/
theorem tendsto_generator (hx : Tendsto x l (𝓝 y)) (ht : ∀ᶠ i in l, P.Tail A (x i)) :
    Tendsto (fun i => M.J (x i)) l (𝓝 (M.J y)) := by
  have hy := tail_of_tendsto hx ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (32 * A)
  rw [mul_zero] at hd
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hδ)).exists
  have hu := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul ((16 : ℝ)^n)
  rw [mul_zero] at hu
  filter_upwards [ht, hu.eventually (gt_mem_nhds hδ)] with i hi hi'
  have h₁ := hi.graph.2 n
  have h₂ := hy.graph.2 n
  rw [dist_comm] at h₁ h₂
  have h₃ := (P.dist_low_derivative n (x i) y).trans_lt hi'
  refine (dist_triangle4_right _ _ (M.J (P.low n (x i))) (M.J (P.low n y))).trans_lt ?_
  change 32 * A * (1/2 : ℝ)^n < ε / 3 at hn
  linarith only [h₁, h₂, h₃, hn]

end UniqueCFT.Diamond.Domain.Resolution
end
