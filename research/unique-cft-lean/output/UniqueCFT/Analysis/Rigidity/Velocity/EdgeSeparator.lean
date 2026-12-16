module

public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! Nonnegative weights exposing the origin on a convex set which
misses the strictly negative orthant. Normalizing the weights does
not require boundedness of the set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem separator {A : Set (ι → ℝ)} (hc : Convex ℝ A) (hz : 0 ∈ A)
    (he : ∀ a ∈ A, ¬∀ i, a i < 0) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i,p i) = 1 ∧
      ∀ a ∈ A, 0 ≤ ∑ i,p i*a i := by
  have hi : interior (Iic (0:ι → ℝ)) = {a | ∀ i, a i < 0} := by
    rw [show Iic (0:ι → ℝ) = Set.univ.pi (fun _ : ι => Iic (0:ℝ)) by
          ext a; simp [Pi.le_def], interior_pi_set (Set.finite_univ)]
    ext a
    simp [Set.mem_pi]
  have hd : Disjoint (interior (Iic (0:ι → ℝ))) A :=
    disjoint_left.mpr fun a ha ha' => he a ha' (by rw [hi] at ha; exact ha)
  have hn : (interior (Iic (0:ι → ℝ))).Nonempty :=
    ⟨fun _ => -1,by rw [hi]; exact fun _ => neg_one_lt_zero⟩
  obtain ⟨L,t,hL,hu,hv⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_Iic _) hc hd hn ⟨_,hz⟩
  have ht : t = 0 :=
    le_antisymm (by simpa using hv _ hz) (by simpa using hu _ self_mem_Iic)
  subst t
  let e i := (Pi.single i 1 : ι → ℝ)
  let w i := L (e i)
  have hw i : 0 ≤ w i := by
    have hh : -e i ∈ Iic (0:ι → ℝ) := by
      intro j
      change -(e i j) ≤ (0:ℝ)
      apply neg_nonpos.mpr
      simp [e,Pi.single_apply]
      split <;> norm_num
    simpa only [map_neg,neg_nonpos,w] using hu _ hh
  have hsum (z : ι → ℝ) : (∑ i,w i*z i) = L z := by
    have h : ∑ i,z i • e i = z := by
      funext i
      simp [e,Pi.single_apply]
    conv => rhs; rw [← h,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm,w]
  have hp : 0 < ∑ i,w i := by
    by_contra! hn
    have hh : ∀ i,w i = 0 := fun i => le_antisymm
      ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans hn) (hw i)
    refine hL ?_
    ext x
    rw [← hsum]
    simp [hh]
  refine ⟨fun i => w i/(∑ j,w j),fun i => div_nonneg (hw i) hp.le,?_,fun a ha => ?_⟩
  · rw [← sum_div,div_self hp.ne']
  simp only [div_mul_eq_mul_div,← sum_div,hsum]
  exact div_nonneg (hv a ha) hp.le

end UniqueCFT.Rigidity.Velocity.Edge
end
