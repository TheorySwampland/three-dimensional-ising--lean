module

public import UniqueCFT.Conformal.Diamond.Closure
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Spectral cutoffs for a modular flow. Only nesting, contraction of the
high-frequency part, and the derivative bound below a given frequency
are used. Neither commutation with the Hamiltonian nor an assumption
about the domain of the original vector is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The part of a spectral resolution needed for a graph estimate.
The low cutoff at level n has frequency at most 16^n. -/
structure Resolution (M : ModularAction E) where
  group : M.GroupLaw
  generator : ∀ x y, HasDerivAt (fun t => M.V t x) y 0 → M.J x = y
  low : ℕ → E →L[ℝ] E
  nested : ∀ n x, low (n + 1) (low n x) = low n x
  contract : ∀ n x, ‖x - low n x‖ ≤ ‖x‖
  smooth : ∀ n x, M.DifferentiableVector (low n x)
  bound : ∀ n x, ‖M.J (low n x)‖ ≤ (16 : ℝ)^n * ‖x‖

namespace Resolution

variable {M : ModularAction E} (P : Resolution M)

/-- Complementary high-frequency part. -/
def high (n : ℕ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P.low n

@[simp] theorem high_apply (n : ℕ) (x : E) : P.high n x = x - P.low n x := rfl

/-- A summable derivative error follows from a slightly faster decay
than the cutoff frequency. -/
def Tail (A : ℝ) (x : E) : Prop :=
  ∀ n : ℕ, ‖P.high n x‖ ≤ A * (1 / 32 : ℝ)^n

variable {P} {A : ℝ} {x : E}

theorem Tail.low_tendsto (h : P.Tail A x) :
    Tendsto (fun n => P.low n x) atTop (𝓝 x) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 32 by norm_num) (by norm_num)).const_mul A
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [norm_sub_rev]
    exact h n) ht

theorem Tail.increment (h : P.Tail A x) (n : ℕ) :
    dist (M.J (P.low n x)) (M.J (P.low (n + 1) x)) ≤ 16 * A * (1/2 : ℝ)^n := by
  have hd := HasDerivAt.fun_sub (P.smooth (n + 1) x) (P.smooth n x)
  have he : M.J (P.low (n + 1) (P.high n x)) =
      M.J (P.low (n + 1) x) - M.J (P.low n x) := by
    rw [high_apply, map_sub, P.nested]
    apply P.generator
    simpa only [map_sub] using hd
  rw [dist_comm, dist_eq_norm, ← he]
  refine (P.bound (n + 1) _).trans ((mul_le_mul_of_nonneg_left (h n)
    (by positivity : 0 ≤ (16 : ℝ)^(n + 1))).trans_eq ?_)
  rw [pow_succ, show (1/2 : ℝ) = 16 * (1/32) by norm_num, mul_pow]
  ring

variable [CompleteSpace E]

/-- The full vector belongs to the strong generator domain, by closure
of the derivative graph. The bound is uniform over any family of vectors
having the same tail constant. -/
theorem Tail.graph (h : P.Tail A x) :
    M.DifferentiableVector x ∧ ∀ n : ℕ,
      dist (M.J (P.low n x)) (M.J x) ≤ 32 * A * (1/2 : ℝ)^n := by
  have hc : CauchySeq (fun n => M.J (P.low n x)) :=
    cauchySeq_of_le_geometric (1 / 2) (16 * A) (by norm_num) h.increment
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hd := P.group.closed h.low_tendsto hy (Eventually.of_forall fun n => P.smooth n x)
  have he := P.generator x y hd
  refine ⟨by unfold ModularAction.DifferentiableVector; rw [he]; exact hd, ?_⟩
  intro n
  rw [he]
  exact (dist_le_of_le_geometric_of_tendsto (1 / 2) (16 * A) (by norm_num)
    h.increment hy n).trans_eq (by ring)

theorem Tail.norm_le (h : P.Tail A x) : ‖M.J x‖ ≤ ‖x‖ + 32 * A := by
  have h₀ := (P.bound 0 x)
  have he := h.graph.2 0
  rw [pow_zero, one_mul] at h₀
  rw [pow_zero, mul_one, dist_comm] at he
  rw [dist_eq_norm] at he
  linarith only [h₀, he, norm_sub_norm_le (M.J x) (M.J (P.low 0 x))]

end Resolution
end UniqueCFT.Diamond.Domain
end
