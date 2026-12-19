module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! Move the distinguished insertions from the front of a separated
configuration to the cut between two background words. The same
equivalence acts on components and positions. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

variable {Λ : Type*} {n k m d : ℕ} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ}

/-- Permutation invariance across two presentations of the same arity. -/
theorem reindex (hK : IsContinuation W K) (e : Fin m ≃ Fin n)
    (l : Fin n → Λ) (x : Config 2 n) (hi : Function.Injective x) :
    K n l x = K m (l ∘ e) (x ∘ e) := by
  have h : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  exact (hK.permutation n l x hi e).symm

private def relocate (e : (Fin k ⊕ Fin m) ≃ Fin n) (d : ℕ) :
    Fin (k + (d + m)) ≃ Fin (d + n) :=
  (finSumFinEquiv : (Fin k ⊕ Fin (d+m)) ≃ Fin (k+(d+m))).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv

private theorem relocate_append {α : Type*} (e : (Fin k ⊕ Fin m) ≃ Fin n)
    (a : Fin d → α) (f : Fin n → α) :
    Fin.append a f ∘ relocate e d =
      Fin.append (fun i => f (e (.inl i))) (Fin.append a (fun j => f (e (.inr j)))) := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simp [relocate]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [relocate]

private theorem single_front {α : Type*} (a : α) (f : Fin n → α) :
    (Fin.cons a f : Fin (n+1) → α) ∘ finCongr (Nat.add_comm 1 n) =
      Fin.append ![a] f :=
  (Fin.append_left_eq_cons ![a] f).symm

private theorem pair_front {α : Type*} (a b : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b f) : Fin (n+2) → α) ∘ finCongr (Nat.add_comm 2 n) =
      Fin.append ![a,b] f := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · rw [Function.comp_apply, Fin.append_left]
    fin_cases i <;> rfl
  · have h : finCongr (Nat.add_comm 2 n) (j.natAdd 2) = j.succ.succ :=
      Fin.ext (Nat.add_comm 2 j.val)
    rw [Function.comp_apply, Fin.append_right, h, Fin.cons_succ, Fin.cons_succ]

/-- Insert one distinguished component at the cut. -/
theorem single_permute (hK : IsContinuation W K) (e : (Fin k ⊕ Fin m) ≃ Fin n)
    (l : Fin n → Λ) (x : Config 2 n) (a : Λ) (q : Point 2)
    (hi : Function.Injective (Fin.cons q x)) :
    K (n+1) (Fin.cons a l) (Fin.cons q x) =
      K (k+(1+m))
        (Fin.append (fun i => l (e (.inl i))) (Fin.append ![a] (fun j => l (e (.inr j)))))
        (Fin.append (fun i => x (e (.inl i))) (Fin.append ![q] (fun j => x (e (.inr j))))) := by
  refine (reindex hK ((relocate e 1).trans (finCongr (Nat.add_comm 1 n)))
    (Fin.cons a l) (Fin.cons q x) hi).trans ?_
  simp only [Equiv.coe_trans, ← Function.comp_assoc, single_front, relocate_append]

/-- Insert the pair at the cut, preserving the order of the two positions. -/
theorem pair_permute (hK : IsContinuation W K) (e : (Fin k ⊕ Fin m) ≃ Fin n)
    (l : Fin n → Λ) (x : Config 2 n) (a : Λ) (q t : Point 2)
    (hi : Function.Injective (Fin.cons q (Fin.cons t x))) :
    K (n+2) (Fin.cons a (Fin.cons a l)) (Fin.cons q (Fin.cons t x)) =
      K (k+(2+m))
        (Fin.append (fun i => l (e (.inl i))) (Fin.append ![a,a] (fun j => l (e (.inr j)))))
        (Fin.append (fun i => x (e (.inl i))) (Fin.append ![q,t] (fun j => x (e (.inr j))))) := by
  refine (reindex hK ((relocate e 2).trans (finCongr (Nat.add_comm 2 n)))
    (Fin.cons a (Fin.cons a l)) (Fin.cons q (Fin.cons t x)) hi).trans ?_
  simp only [Equiv.coe_trans, ← Function.comp_assoc, pair_front, relocate_append]

/-- Exchanging the two positions leaves their common component unchanged. -/
theorem pair_swap (hK : IsContinuation W K) (l : Fin n → Λ) (x : Config 2 n)
    (a : Λ) (q t : Point 2) (hi : Function.Injective (Fin.cons q (Fin.cons t x))) :
    K (n+2) (Fin.cons a (Fin.cons a l)) (Fin.cons q (Fin.cons t x)) =
      K (n+2) (Fin.cons a (Fin.cons a l)) (Fin.cons t (Fin.cons q x)) :=
  (hK.permutation (n+2) (Fin.cons a (Fin.cons a l)) _ hi (Equiv.swap 0 1)).symm.trans
    (congrArg₂ (K (n+2)) (Matrix.cons_cons_comp_swap_zero_one a a l)
      (Matrix.cons_cons_comp_swap_zero_one q t x))

#check @reindex
#print axioms reindex
#check @single_permute
#print axioms single_permute
#check @pair_permute
#print axioms pair_permute
#check @pair_swap
#print axioms pair_swap

end StressTensor.IsingIII.OPE.Buffered.Observation
