module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common local comparison velocity controls an entire row of
updates, in any fixed order. Once a full update has occurred, every
subsequent active projection preserves a common convex target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Real
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y u v z w : E} {r k L m δ : ℝ} {t : Finset E} {N : ℕ}
    {K : Set E} {p : List (Pass E)} {B : E → Body E}

theorem run_mem (hK : Convex ℝ K)
    (hh : ∀ a ∈ p, 0 < a.weight x → ∀ v, v-a.slope • (x-a.center) ∈ a.ball.carrier → v ∈ K)
    (hu : u ∈ K ∨ ∃ a ∈ p, a.weight x = 1) : run p x u ∈ K := by
  induction p generalizing u with
  | nil => simpa [run] using hu
  | cons a p ih =>
    rw [run]
    refine ih (fun b hb => hh b (List.mem_cons_of_mem _ hb)) ?_
    rcases hu with hu | ⟨b,hb,hb'⟩
    · left
      rcases (a.bounds x).1.eq_or_lt with he | he
      · rwa [a.step_off he.symm]
      have hw := hh a List.mem_cons_self he _ (a.ball.adjust_mem _ _ u)
      exact hK hu hw (sub_nonneg.mpr (a.bounds _).2) (a.bounds _).1 (sub_add_cancel _ _)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl (hh b List.mem_cons_self (hb'.symm ▸ zero_lt_one) _ (b.step_on hb' u))
    exact Or.inr ⟨b,hb,hb'⟩

theorem batch_mem (hr : 0 < r) (hK : Convex ℝ K)
    (hh : ∀ z ∈ t, ‖x-z‖ < 2*r → ∀ v, v-k • (x-z) ∈ (B z).carrier → v ∈ K)
    (ht : ∃ z ∈ t, ‖x-z‖ ≤ r) (u : E) : run (batch r k B t) x u ∈ K := by
  refine run_mem hK ?_ (Or.inr ?_)
  · intro a ha hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact hh _ (Finset.mem_toList.mp hz) (spread_active B hr hw)
  obtain ⟨z,hz,he⟩ := ht
  exact ⟨_,List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩,spread_full B hr he⟩

theorem batch_active (hr : 0 < r)
    (h : ∀ z ∈ t, ‖x-z‖ < 2*r → w-k • (x-z) ∈ (B z).carrier) :
    active (batch r k B t) x w := by
  intro a ha hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact h _ (Finset.mem_toList.mp hz) (spread_active B hr hw)

theorem active_near (h : active p x z) (u : E) : ‖run p x u-z‖ ≤ ‖u-z‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (spend_nonneg _ _ _)).trans (descent_active h u))
    (norm_nonneg _)

theorem active_move (h : active p x z) (u : E) : ‖run p x u-u‖ ≤ 2*‖u-z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z,two_mul]
  exact add_le_add (active_near h u) le_rfl

theorem batch_cost (hr : 0 < r) (h : PackingBound r N t) (hδ : 0 ≤ δ)
    (hx : active (batch r k B t) x z) (hy : active (batch r k B t) y w)
    (hu : ‖u-z‖ ≤ δ*r) (hv : ‖v-w‖ ≤ δ*r) :
    cost (batch r k B t) x y u v ≤ √(8*N)*δ*‖y-x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (cost_sq_active hx hy u v).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (batch_bound B k hr h x y) zero_le_two)
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (pow_le_pow_left₀ (norm_nonneg _) hv 2)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow (√(8*N)*δ),mul_pow (√(8*N)),sq_sqrt (by positivity)]
  field_simp
  ring

theorem batch_increment (hr : 0 < r) (h : PackingBound r N t) (hδ : 0 ≤ δ)
    (hl : L ≤ k) (hi : Increment L m x y u v)
    (hx : active (batch r k B t) x z) (hy : active (batch r k B t) y w)
    (hu : ‖u-z‖ ≤ δ*r) (hv : ‖v-w‖ ≤ δ*r) :
    Increment k (m-√(8*N)*δ) x y (run (batch r k B t) x u) (run (batch r k B t) y v) :=
  run_increment (batch_ordered B r t hl) hi (batch_cost hr h hδ hx hy hu hv)

end UniqueCFT.Rigidity.Velocity.Pass
end
