module

public import UniqueCFT.Analysis.Rigidity.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A contraction to the origin that keeps the residual on each path
within a fixed multiple of its value at the endpoint. Neither a smooth
parametrization nor injectivity of the contraction is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

structure ControlledCone (S : Set E) (v : E → ℝ) where
  path : ℝ → E → E
  C : ℝ
  one : 1 ≤ C
  start : ∀ x ∈ S, path 0 x = 0
  finish : ∀ x ∈ S, path 1 x = x
  stays : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, path t x ∈ S
  height : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, v (path t x) ≤ C * v x
  speed : ∀ x ∈ S, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    ‖path s x - path t x‖ ≤ C * ‖x‖ * |s-t|
  space : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
    ‖path t x - path t y‖ ≤ C * ‖x-y‖

def time (n i : ℕ) := (i:ℝ) / n

theorem time_start (n : ℕ) : time n 0 = 0 := by simp [time]

theorem time_finish {n : ℕ} (hn : 0 < n) : time n n = 1 := by
  rw [time,div_self (by positivity)]

theorem time_mem {i n : ℕ} (hn : 0 < n) (hi : i ≤ n) : time n i ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem time_step (n i : ℕ) : time n (i+1) - time n i = 1/(n:ℝ) := by
  rw [time,time,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]

namespace ControlledCone

variable {S : Set E} {v : E → ℝ} {x y : E}
    {n i : ℕ} (q : ControlledCone S v)

theorem pos : 0 < q.C := zero_lt_one.trans_le q.one

def sample (n : ℕ) (x : E) (i : ℕ) := q.path (time n i) x

theorem mem (hx : x ∈ S) (hn : 0 < n) (hi : i ≤ n) : q.sample n x i ∈ S :=
  q.stays _ (time_mem hn hi) _ hx

theorem value (hx : x ∈ S) (hn : 0 < n) (hi : i ≤ n) : v (q.sample n x i) ≤ q.C * v x :=
  q.height _ (time_mem hn hi) _ hx

theorem step (hx : x ∈ S) (hn : 0 < n) (hi : i < n) :
    ‖q.sample n x (i+1) - q.sample n x i‖ ≤ q.C * ‖x‖ / n := by
  refine (q.speed _ hx _ (time_mem hn hi) _ (time_mem hn hi.le)).trans_eq ?_
  rw [time_step,abs_of_nonneg (by positivity),mul_one_div]

theorem side (hx : x ∈ S) (hy : y ∈ S) (hn : 0 < n) (hi : i ≤ n) :
    ‖q.sample n x i - q.sample n y i‖ ≤ q.C * ‖x-y‖ :=
  q.space _ (time_mem hn hi) _ hx _ hy

variable [NormedSpace ℝ E] {ω : Form E} {K : ℝ}

def price (ω : Form E) (n : ℕ) (x : E) := work ω (q.sample n x) n

theorem bound (hK : 0 ≤ K) (hb : ∀ x ∈ S, ‖ω x‖ ≤ K * v x)
    (hx : x ∈ S) (hv : 0 ≤ v x) (hn : 0 < n) :
    |q.price ω n x| ≤ K * (q.C * v x) * (q.C * ‖x‖) := by
  refine work_le hn (mul_nonneg hK (mul_nonneg q.pos.le hv)) ?_ (fun _ hi => q.step hx hn hi)
  exact fun _ hi => (hb _ (q.mem hx hn hi)).trans (mul_le_mul_of_nonneg_left
    (q.value hx hn hi) hK)

end ControlledCone
end UniqueCFT.Rigidity
end
