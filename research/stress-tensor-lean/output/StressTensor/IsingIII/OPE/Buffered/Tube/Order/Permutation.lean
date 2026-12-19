module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite

/-! Compatible time orders are connected by adjacent swaps inside ties. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation

variable {n : ℕ}

private theorem compatible_swap {X : Config 2 (n + 1)} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Compatible X σ) (i : Fin n) (ht : X (σ i.castSucc) 0 = X (σ i.succ) 0) :
    Compatible X (σ * Equiv.swap i.castSucc i.succ) := by
  have he : (fun j => X ((σ * Equiv.swap i.castSucc i.succ) j) 0) =
      (fun j => X (σ j) 0) := by
    funext j
    rw [Equiv.Perm.mul_apply]
    by_cases h : j = i.castSucc
    · subst j
      rw [Equiv.swap_apply_left, ht]
    by_cases h' : j = i.succ
    · subst j
      rw [Equiv.swap_apply_right, ht]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  unfold Compatible
  rw [he]
  exact hσ

/-- To pass from one compatible ordering to another it suffices to preserve
the assertion under adjacent transpositions of slots with the same time. -/
theorem compatible_induction {X : Config 2 (n + 1)} {π ρ : Equiv.Perm (Fin (n + 1))}
    (hπ : Compatible X π) (hρ : Compatible X ρ) (P : Equiv.Perm (Fin (n + 1)) → Prop)
    (h0 : P π) (hstep : ∀ σ : Equiv.Perm (Fin (n + 1)), Compatible X σ →
      ∀ i : Fin n, X (σ i.castSucc) 0 = X (σ i.succ) 0 → P σ →
      P (σ * Equiv.swap i.castSucc i.succ)) : P ρ := by
  classical
  -- Minimize the list of target positions among the orders satisfying P.
  let S : Set (Equiv.Perm (Fin (n + 1))) := {σ | Compatible X σ ∧ P σ}
  let rank (σ : Equiv.Perm (Fin (n + 1))) : Lex (Fin (n + 1) → Fin (n + 1)) :=
    toLex (fun j => ρ.symm (σ j))
  obtain ⟨σ, hσP, hmin⟩ := Set.exists_min_image S rank (Set.toFinite S) ⟨π, hπ, h0⟩
  obtain ⟨hσ, hP⟩ : Compatible X σ ∧ P σ := hσP
  have hm : StrictMono (fun j => ρ.symm (σ j)) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    by_contra hlt
    have hne : ρ.symm (σ i.castSucc) ≠ ρ.symm (σ i.succ) :=
      ρ.symm.injective.ne (σ.injective.ne i.castSucc_lt_succ.ne)
    have hd : ρ.symm (σ i.succ) < ρ.symm (σ i.castSucc) :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    -- An adjacent inversion in target positions must be a time tie.
    have ht : X (σ i.castSucc) 0 = X (σ i.succ) 0 := by
      apply le_antisymm (hσ i.castSucc_lt_succ.le)
      simpa only [Equiv.apply_symm_apply] using hρ hd.le
    have hmem : σ * Equiv.swap i.castSucc i.succ ∈ S :=
      ⟨compatible_swap hσ i ht, hstep σ hσ i ht hP⟩
    have hbetter : rank (σ * Equiv.swap i.castSucc i.succ) < rank σ := by
      refine ⟨i.castSucc, ?_, ?_⟩
      · intro j hj
        change ρ.symm ((σ * Equiv.swap i.castSucc i.succ) j) = ρ.symm (σ j)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans i.castSucc_lt_succ).ne]
      · change ρ.symm ((σ * Equiv.swap i.castSucc i.succ) i.castSucc) < ρ.symm (σ i.castSucc)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact hd
    exact hbetter.not_ge (hmin _ hmem)
  have he : σ = ρ := by
    apply Equiv.ext
    intro j
    have hj : ρ.symm (σ j) = j := hm.apply_eq
    exact ρ.symm.injective (hj.trans (ρ.symm_apply_apply j).symm)
  exact he ▸ hP

#check @compatible_induction
#print axioms compatible_induction

end StressTensor.IsingIII.OPE.Buffered.Tube
