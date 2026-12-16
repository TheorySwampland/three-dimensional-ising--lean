module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Fit a single decreasing family of speeds to compact intervals.
A one-sided Lipschitz condition between each pair of intervals
suffices. The index set may be infinite and radii may repeat. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

structure Blend (u : ℝ → ℝ) (C L : ℝ) : Prop where
  bounds : ∀ x, u x ∈ Icc (1:ℝ) C
  anti : Antitone u
  drop : ∀ x y, x ≤ y → u x - u y ≤ L*(y-x)

namespace Blend

variable {ι : Type*} {C L ε : ℝ}

private theorem scalar (hC : 1 ≤ C) (hL : 0 ≤ L) (r l : ι → ℝ) (hl : ∀ i, l i ≤ C) :
    ∃ u : ℝ → ℝ, Blend u C L ∧ (∀ i, l i ≤ u (r i)) ∧
      ∀ x b, 1 ≤ b → (∀ i, l i ≤ b+L*max (x-r i) 0) → u x ≤ b := by
  let A (x : ℝ) := insert 1 (range fun i => l i-L*max (x-r i) 0)
  let u (x : ℝ) := sSup (A x)
  have ha (x : ℝ) : (A x).Nonempty := ⟨1,mem_insert _ _⟩
  have hb (x : ℝ) : ∀ b ∈ A x, b ≤ C := by
    rintro b (rfl|⟨i,rfl⟩)
    · exact hC
    exact (sub_le_self _ (mul_nonneg hL (le_max_right _ _))).trans (hl i)
  have hh (x : ℝ) : 1 ≤ u x := le_csSup ⟨C,hb x⟩ (mem_insert _ _)
  have hm (x : ℝ) (i : ι) : l i-L*max (x-r i) 0 ≤ u x :=
    le_csSup ⟨C,hb x⟩ (Or.inr ⟨i,rfl⟩)
  have hu (x b : ℝ) (hb : 1 ≤ b) (hi : ∀ i, l i ≤ b+L*max (x-r i) 0) : u x ≤ b := by
    apply csSup_le (ha x)
    rintro t (rfl|⟨i,rfl⟩)
    · exact hb
    exact sub_le_iff_le_add.mpr (hi i)
  refine ⟨u,⟨fun x => ⟨hh x,csSup_le (ha x) (hb x)⟩,?_,?_⟩,?_,hu⟩
  · intro x y hxy
    refine hu y _ (hh x) (fun i => ?_)
    exact (sub_le_iff_le_add.mp (hm x i)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy _) le_rfl) hL) _)
  · intro x y hxy
    apply sub_le_iff_le_add'.mpr
    refine hu x _ ((hh y).trans (le_add_of_nonneg_right
      (mul_nonneg hL (sub_nonneg.mpr hxy)))) (fun i => ?_)
    have hv : max (y-r i) 0 ≤ (y-x)+max (x-r i) 0 :=
      max_le (by linarith only [le_max_left (x-r i) 0])
        (add_nonneg (sub_nonneg.mpr hxy) (le_max_right _ _))
    linarith only [hm y i,mul_le_mul_of_nonneg_left hv hL]
  intro i
  simpa using hm (r i) i

theorem select (hC : 1 ≤ C) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (r : ι → ℝ) (K : ι → Set ℝ)
    (h : ∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i) ∧ K i ⊆ Icc (1:ℝ) C)
    (hp : ∀ i j, ∃ a ∈ K i, ∃ b ∈ K j, a ≤ b+ε+L*max (r j-r i) 0) :
    ∃ u : ℝ → ℝ, Blend u C L ∧ ∀ i, ∃ b ∈ K i, |u (r i)-b| ≤ ε := by
  choose l hl hmin using fun i => (h i).2.1.exists_isMinOn (h i).1 continuousOn_id
  choose v hv hmax using fun i => (h i).2.1.exists_isMaxOn (h i).1 continuousOn_id
  obtain ⟨u,hu,hl',hb⟩ := scalar hC hL r l (fun i => ((h i).2.2.2 (hl i)).2)
  refine ⟨u,hu,fun j => ?_⟩
  have he : u (r j) ≤ v j+ε := by
    refine hb _ _ (((h j).2.2.2 (hv j)).1.trans (le_add_of_nonneg_right hε)) (fun i => ?_)
    obtain ⟨a,ha,b,hb,hg⟩ := hp i j
    exact (hmin i ha).trans (hg.trans (add_le_add_left (add_le_add_left (hmax j hb) _) _))
  rcases le_total (u (r j)) (v j) with hj|hj
  · have hm := (h j).2.2.1.ordConnected.out (hl j) (hv j) ⟨hl' j,hj⟩
    exact ⟨u (r j),hm,by simpa using hε⟩
  exact ⟨v j,hv j,by rw [abs_of_nonneg (sub_nonneg.mpr hj)]; linarith only [he]⟩

end Blend
end UniqueCFT.Rigidity.Velocity
end
