module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform number of separated families suffices for a covering
at every scale. The centers belong to the target set. The same
bound works when the outer radii are a prescribed multiple of the
covering radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Net

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ}

def Apart (r : ℝ) (s : Finset E) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ ‖x-y‖

theorem thin (s : Finset E) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset E, t ⊆ s ∧ Apart r t ∧ ∀ x ∈ s, ∃ y ∈ t, ‖x-y‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp [Apart],by simp⟩
  | @insert x s _ ih =>
    obtain ⟨t,ht,hs,h⟩ := ih
    by_cases hx : ∃ y ∈ t, ‖x-y‖ ≤ r
    · refine ⟨t,ht.trans (Finset.subset_insert ..),hs,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      exact h y hy
    have hb (y) (hy : y ∈ t) : r ≤ ‖x-y‖ :=
      le_of_lt (lt_of_not_ge fun he => hx ⟨y,hy,he⟩)
    refine ⟨insert x t,Finset.insert_subset_insert x ht,?_,?_⟩
    · intro a ha b hb' hn
      rcases Finset.mem_insert.mp ha with hax | hat <;>
        rcases Finset.mem_insert.mp hb' with hbx | hbt
      · exact False.elim (hn (hax.trans hbx.symm))
      · rw [hax]
        exact hb b hbt
      · rw [hbx,norm_sub_rev]
        exact hb a hat
      exact hs a hat b hbt hn
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨_,Finset.mem_insert_self _ _,by simpa using hr.le⟩
    obtain ⟨z,hz,he⟩ := h y hy
    exact ⟨z,Finset.mem_insert_of_mem hz,he⟩

variable [NormedSpace ℝ E] [ProperSpace E]

theorem packing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (c : ℝ) :
    ∃ N : ℕ, ∀ r > (0:ℝ), ∀ (z : E) (s : Finset E), Apart r s →
      (∀ x ∈ s, ‖x-z‖ ≤ c*r) → s.card ≤ N := by
  obtain ⟨T,_,ht,hT⟩ := (isCompact_closedBall (0:E) c).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨ht.toFinset.card,?_⟩
  intro r hr z s hs hc
  let w := fun x : E => r⁻¹ • (x-z)
  have hp (x) (hx : x ∈ s) : ∃ y ∈ T, ‖w x-y‖ < 1/2 := by
    have hw : w x ∈ closedBall (0:E) c := by
      unfold w
      rw [mem_closedBall_zero_iff,norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr,mul_comm]
      exact hc x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hT hw)
    obtain ⟨hy',hd⟩ := mem_iUnion.mp hy
    exact ⟨y,hy',by rwa [← dist_eq_norm]⟩
  choose! f hf hg using hp
  apply Finset.card_le_card_of_injOn f (fun x hx => ht.mem_toFinset.mpr (hf x hx))
  intro x hx y hy he
  by_contra hn
  have hu := hg x hx
  rw [he] at hu
  have hd := norm_sub_le_norm_sub_add_norm_sub (w x) (f y) (w y)
  rw [norm_sub_rev (f y) (w y)] at hd
  have hl : ‖w x-w y‖ < 1 := by linarith only [hu,hg y hy,hd]
  unfold w at hl
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_lt_iff₀ hr,mul_one] at hl
  exact hl.not_ge (hs x hx y hy hn)

end UniqueCFT.Rigidity.Velocity.Net
end
