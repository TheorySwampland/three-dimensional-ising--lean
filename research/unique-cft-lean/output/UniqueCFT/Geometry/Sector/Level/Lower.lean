module

public import UniqueCFT.Geometry.Sector.Level.Grid
import Mathlib.Tactic.Linarith

/-! Inserting arbitrary prices in a finite family of unoccupied
cells gives a lower bound. At a common height the seam limit exactly
exhausts the full price. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

variable {ι : Type} {i : ι}

namespace Grid
variable (g : Grid ι)

theorem lower (h : Laws H) (hc : 0 < c) (hf : Band c d F)
    (hg : Band c d G) (hfg : F ≤ G) (T : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ T, t i ∈ Icc c d)
    (hF : ∀ i ∈ T, ∀ x ∈ g.zone i, F x = c)
    (hG : ∀ i ∈ T, ∀ x ∈ g.zone i, t i ≤ G x) :
    cost H c F + (∑ i ∈ T, g.price H c (t i) i) ≤ cost H c G := by
  classical
  induction T using Finset.induction_on generalizing F with
  | empty => simpa using h.cost_mono hc hf hg hfg
  | @insert i T hi ih =>
    have h₀ := Finset.mem_insert_self i T
    have ha := ht i h₀
    rw [Finset.sum_insert hi]
    suffices hm : g.price H c (t i) i ≤
        cost H c G - (cost H c F + ∑ j ∈ T, g.price H c (t j) j) by linarith only [hm]
    apply g.price_le
    intro n
    have he : g.block c (t i) i n ≤ G := by
      intro x
      by_cases hx : x ∈ g.core i n
      · rw [g.block_in hx]
        exact hG i h₀ x (g.subset i n hx)
      rw [g.block_out hx]
      exact (hg.bounds x).1
    have hm : ∀ j ∈ T, ∀ x ∈ g.zone j, (F ⊔ g.block c (t i) i n) x = c := by
      intro j hj x hx
      have hn : i ≠ j := fun h' => hi (h'.symm ▸ hj)
      rw [Pi.sup_apply,hF j (Finset.mem_insert_of_mem hj) x hx,g.block_other hn hx,sup_idem]
    have hi' := ih (hf.sup (g.block_band ha i n)) (sup_le hfg he)
      (fun j hj => ht j (Finset.mem_insert_of_mem hj)) hm
      (fun j hj => hG j (Finset.mem_insert_of_mem hj))
    rw [g.insert_block h hc hf ha (hF i h₀)] at hi'
    linarith only [hi']

theorem cover (h : Laws H) (hc : 0 < c) (hd : c ≤ d) (n : ℕ) (T : Finset ι) :
    ∃ F, Band c d F ∧ cost H c F = ∑ i ∈ T, cost H c (g.block c d i n) ∧
      (∀ i ∈ T, ∀ x ∈ g.core i n, F x = d) ∧
      (∀ i ∉ T, ∀ x ∈ g.zone i, F x = c) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨flat c, flat_band (left_mem_Icc.mpr hd), by simp [cost], ?_, fun _ _ _ _ => rfl⟩
    simp
  | @insert i T hi ih =>
    obtain ⟨F,hf,he,ht,h₀⟩ := ih
    have hp := right_mem_Icc.mpr hd
    refine ⟨F ⊔ g.block c d i n,hf.sup (g.block_band hp i n),?_,?_,?_⟩
    · rw [g.insert_block h hc hf hp (h₀ i hi),he,Finset.sum_insert hi,add_comm]
    · intro j hj x hx
      rw [Pi.sup_apply]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [g.block_in hx,sup_eq_right.mpr (hf.bounds x).2]
      rw [ht j hj x hx,sup_eq_left.mpr ((g.block_band hp i n).bounds x).2]
    intro j hj x hx
    have hh : i ≠ j := fun e => hj (e ▸ Finset.mem_insert_self _ _)
    rw [Pi.sup_apply,h₀ j (fun hm => hj (Finset.mem_insert_of_mem hm)) x hx,
      g.block_other hh hx,sup_idem]

variable [Fintype ι]

theorem total (h : Laws H) (hc : 0 < c) (hd : c ≤ d) :
    ∑ i, g.price H c d i = cost H c (flat d) := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp [cost]
  apply le_antisymm
  · simpa only [cost, sub_self,zero_add] using g.lower h hc
      (flat_band (left_mem_Icc.mpr hd)) (flat_band (right_mem_Icc.mpr hd))
      (fun _ => hd) Finset.univ (fun _ => d) (fun _ _ => right_mem_Icc.mpr hd)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
  choose F hf he ht _ using fun n => g.cover h hc hd n Finset.univ
  have hl := h.fill g.seams hc hd' hf g.positive g.shrink (by
    intro n x hx
    obtain ⟨i,hi⟩ := g.full n x hx
    exact ht n i (Finset.mem_univ _) x hi)
  apply le_of_tendsto ((tendsto_const_nhds (x := H (flat c))).sub hl)
  refine Eventually.of_forall fun n => ?_
  change cost H c (F n) ≤ _
  rw [he]
  exact Finset.sum_le_sum fun i _ => g.block_le h hc hd i n

end Grid

end UniqueCFT.Geometry.Sector.Level
end
