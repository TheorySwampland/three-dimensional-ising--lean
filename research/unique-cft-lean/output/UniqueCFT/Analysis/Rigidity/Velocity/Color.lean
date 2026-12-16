module

public import UniqueCFT.Analysis.Rigidity.Velocity.Net
import Mathlib.Tactic.Linarith

/-! A bounded coloring for separated updates. Enlarging all the
covering balls by any fixed factor requires only a bounded number
of passes, uniformly in the diameter and the number of points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Net

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {r c : ℝ} {N : ℕ}

theorem color (hp : ∀ (z : E) (s : Finset E), Apart r s →
    (∀ x ∈ s, ‖x-z‖ ≤ c*r) → s.card ≤ N)
    (s : Finset E) (hs : Apart r s) :
    ∃ f : E → Fin (N+1), ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → c*r ≤ ‖x-y‖ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x s hx ih =>
    have hi : Apart r s := fun a ha b hb =>
      hs a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    obtain ⟨f,hf⟩ := ih hi
    let W := s.filter (fun y => ‖y-x‖ ≤ c*r)
    have hW : W ⊆ s := Finset.filter_subset _ _
    have hn : W.card ≤ N := hp x W (fun a ha b hb => hi a (hW ha) b (hW hb))
      (fun _ ha => (Finset.mem_filter.mp ha).2)
    have hc : (W.image f).card < (Finset.univ : Finset (Fin (N+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hn)
    obtain ⟨i,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hfar (y) (hy : y ∈ s) (he' : f y = i) : c*r ≤ ‖y-x‖ := by
      by_contra! ht
      exact he (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,ht.le⟩,he'⟩)
    let g := Function.update f x i
    have hg (a) (ha : a ∈ s) : g a = f a :=
      Function.update_of_ne (show a ≠ x from fun he => hx (he ▸ ha)) _ _
    have gx : g x = i := Function.update_self ..
    refine ⟨g,?_⟩
    intro a ha b hb hab he'
    rcases Finset.mem_insert.mp ha with hax | hat <;>
      rcases Finset.mem_insert.mp hb with hbx | hbt
    · exact False.elim (hab (hax.trans hbx.symm))
    · rw [hax,norm_sub_rev]
      rw [hax] at he'
      exact hfar _ hbt ((hg _ hbt).symm.trans (he'.symm.trans gx))
    · rw [hbx]
      rw [hbx] at he'
      exact hfar _ hat ((hg _ hat).symm.trans (he'.trans gx))
    exact hf a hat b hbt hab ((hg _ hat).symm.trans (he'.trans (hg _ hbt)))

variable [NormedSpace ℝ E] [ProperSpace E]

theorem uniform (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (c : ℝ) :
    ∃ N : ℕ, ∀ r > (0:ℝ), ∀ S : Set E, IsCompact S →
      ∃ (t : Finset E) (f : E → Fin N), (t : Set E) ⊆ S ∧
        (∀ x ∈ S, ∃ y ∈ t, ‖x-y‖ ≤ r) ∧
        (∀ x ∈ t, ∀ y ∈ t, x ≠ y → f x = f y → c*r ≤ ‖x-y‖) := by
  obtain ⟨N,hN⟩ := packing E (2*c)
  refine ⟨N+1,?_⟩
  intro r hr S hS
  obtain ⟨s,hs,hf,hc⟩ := hS.finite_cover_balls (half_pos hr)
  obtain ⟨t,ht,h₁,h₂⟩ := thin hf.toFinset (half_pos hr)
  obtain ⟨f,hf'⟩ := color (hN _ (half_pos hr)) t h₁
  refine ⟨t,f,fun _ hx => hs (hf.mem_toFinset.mp (ht hx)),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hy',hxy⟩ := mem_iUnion.mp hy
    obtain ⟨z,hz,hyz⟩ := h₂ y (hf.mem_toFinset.mpr hy')
    refine ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub x y z).trans ?_⟩
    have hh := mem_ball.mp hxy
    rw [dist_eq_norm] at hh
    linarith only [hh,hyz]
  intro x hx y hy hn he
  linarith only [hf' x hx y hy hn he]

end UniqueCFT.Rigidity.Velocity.Net
end
