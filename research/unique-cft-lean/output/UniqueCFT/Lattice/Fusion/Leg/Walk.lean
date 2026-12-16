module

public import UniqueCFT.Lattice.Mirror.Center
import IsingI.Harnack.Cut
import Mathlib.Tactic.Ring

/-! The even sublattice is connected by steps across integer mirrors.
The path stays in the original cube and its length is at most the sum
of the absolute coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing

/-- The reflection exchanges two sites one unit from the mirror center. -/
structure MirrorStep (x y o : Site) (i : Fin 3) : Prop where
  left : latticeRadius (x-o) ≤ 1
  right : latticeRadius (y-o) ≤ 1
  reflect : siteReflection o i x = y
  reverse : siteReflection o i y = x

private def length (x : Site) : ℕ := ∑ i, (x i).natAbs

private theorem shorter {x : Site} (hx : x ≠ 0) (he : ∀ i, x i % 2 = 0) :
    ∃ (y o : Site) (i : Fin 3), MirrorStep x y o i ∧ latticeRadius o ≤ latticeRadius x ∧
      latticeRadius y ≤ latticeRadius x ∧ (∀ j, y j % 2 = 0) ∧ length y < length x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let d : ℤ := if 0 < x i then 1 else -1
  let y := Function.update x i (x i - 2*d)
  let o := Function.update x i (x i - d)
  have hei := he i
  have hi' : (y i).natAbs < (x i).natAbs := by
    simp only [y,Function.update_self]
    unfold d
    split <;> omega
  have hm (j : Fin 3) : (y j).natAbs ≤ (x j).natAbs := by
    by_cases hj : j = i
    · exact hj.symm ▸ hi'.le
    · simp [y,hj]
  refine ⟨y,o,i,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [o,Pi.sub_apply,Function.update_self]
      unfold d
      split <;> omega
    · simp [o,hj]
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [o,y,Pi.sub_apply,Function.update_self]
      unfold d
      split <;> omega
    · simp [o,y,hj]
  · ext j
    by_cases hj : j = i
    · subst j
      simp only [siteReflection,reflectSite_apply,o,y,Pi.add_apply,Pi.sub_apply,Function.update_self]
      ring
    · simp [siteReflection,reflectSite_apply,o,y,hj]
  · ext j
    by_cases hj : j = i
    · subst j
      simp only [siteReflection,reflectSite_apply,o,y,Pi.add_apply,Pi.sub_apply,Function.update_self]
      ring
    · simp [siteReflection,reflectSite_apply,o,y,hj]
  · refine Finset.sup_le fun j _ => le_trans ?_ (IsingI.Harnack.coord_bound x j)
    by_cases hj : j = i
    · subst j
      simp only [o,Function.update_self]
      unfold d
      split <;> omega
    · simp [o,hj]
  · exact Finset.sup_le fun j _ => (hm j).trans (IsingI.Harnack.coord_bound x j)
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [y,Function.update_self]
      omega
    · simpa only [y,Function.update_of_ne hj] using he j
  · exact Finset.sum_lt_sum (fun j _ => hm j) ⟨i,Finset.mem_univ _,hi'⟩

private theorem telescope {F : Site → ℝ} {R : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x y o i, latticeRadius o ≤ R → MirrorStep x y o i → |F x - F y| ≤ A)
    (x : Site) (he : ∀ i, x i % 2 = 0) (hx : latticeRadius x ≤ R) :
    |F x - F 0| ≤ A * length x := by
  by_cases hz : x = 0
  · rw [hz,sub_self,abs_zero]
    positivity
  obtain ⟨y,o,i,hs,ho,hy,he',hl⟩ := shorter hz he
  apply (abs_sub_le (F x) (F y) (F 0)).trans
  refine (add_le_add (h _ _ _ _ (ho.trans hx) hs)
    (telescope ha h y he' (hy.trans hx))).trans ?_
  rw [add_comm,← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) ha
termination_by length x

theorem mirror_walk {F : Site → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (x : Site) (he : ∀ i, x i % 2 = 0)
    (h : ∀ y z o i, latticeRadius o ≤ latticeRadius x → MirrorStep y z o i →
      |F y - F z| ≤ A) :
    |F x - F 0| ≤ A * (3 * (latticeRadius x : ℝ)) := by
  apply (telescope ha h x he le_rfl).trans
  apply mul_le_mul_of_nonneg_left _ ha
  have hl : length x ≤ 3 * latticeRadius x := by
    simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul,length] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).natAbs) (latticeRadius x)
        (fun i _ => IsingI.Harnack.coord_bound x i)
  exact_mod_cast hl

end UniqueCFT.Fusion
end
