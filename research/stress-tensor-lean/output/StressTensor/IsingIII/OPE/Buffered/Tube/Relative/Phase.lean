module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Point
public import UniqueCFT.Field.Ordered.TailMomentum

/-! Separate the momentum dual to a relative displacement from that
dual to the old configuration. No order or cone hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction QFTInfra.Foundation UniqueCFT.GNS

variable {n : ℕ}

/-- Remove slot `j` while adding its momentum to the surviving slot `i`. -/
def merge (j : Fin (n + 1)) (i : Fin n) (p : Momentum (n + 1)) : Momentum n :=
  flattenCLEquivReal n (2 + 1)
    (fun k => flatPoint p (j.succAbove k) + if k = i then flatPoint p j else 0)

/-- Momentum paired with the displacement of the inserted point. -/
def child (j : Fin (n + 1)) (p : Momentum (n + 1)) : Point 2 :=
  flatPoint p j

theorem flatPoint_merge (j : Fin (n + 1)) (i : Fin n) (p : Momentum (n + 1)) (k : Fin n) :
    flatPoint (merge j i p) k =
      flatPoint p (j.succAbove k) + if k = i then flatPoint p j else 0 := by
  unfold merge flatPoint
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Split off a relative momentum in particle coordinates, before flattening. -/
def mergeSlots (j : Fin (n + 1)) (i : Fin n) :
    Config 2 (n + 1) ≃L[ℝ] (Config 2 n × Point 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := ((fun k => p (j.succAbove k) + if k = i then p j else 0), p j)
      invFun q := j.insertNth q.2 (fun k => q.1 k - if k = i then q.2 else 0)
      left_inv := by
        intro p
        refine Fin.insertNth_eq_iff.mpr ⟨rfl, ?_⟩
        funext k
        exact add_sub_cancel_right _ _
      right_inv := by
        intro q
        refine Prod.ext ?_ ?_
        · funext k
          simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, sub_add_cancel]
        · simp only [Fin.insertNth_apply_same]
      map_add' := by
        intro p q
        refine Prod.ext ?_ rfl
        funext k
        change p (j.succAbove k) + q (j.succAbove k) + (if k = i then p j + q j else 0) =
          (p (j.succAbove k) + if k = i then p j else 0) +
            (q (j.succAbove k) + if k = i then q j else 0)
        by_cases h : k = i
        · simp only [ite_eq_left h]
          exact add_add_add_comm _ _ _ _
        · simp only [ite_eq_right h, add_zero]
      map_smul' := by
        intro t p
        refine Prod.ext ?_ rfl
        funext k
        change t • p (j.succAbove k) + (if k = i then t • p j else 0) =
          t • (p (j.succAbove k) + if k = i then p j else 0)
        by_cases h : k = i
        · simp only [ite_eq_left h, smul_add]
        · simp only [ite_eq_right h, add_zero] }

/-- The merged momentum and the relative momentum recover all original slots. -/
def mergeEquiv (j : Fin (n + 1)) (i : Fin n) :
    Momentum (n + 1) ≃L[ℝ] (Momentum n × Point 2) :=
  (flattenCLEquivReal (n + 1) (2 + 1)).symm.trans ((mergeSlots j i).trans
    ((flattenCLEquivReal n (2 + 1)).prodCongr (ContinuousLinearEquiv.refl ℝ (Point 2))))

theorem mergeEquiv_apply (j : Fin (n + 1)) (i : Fin n) (p : Momentum (n + 1)) :
    mergeEquiv j i p = (merge j i p, child j p) := rfl

private theorem pair_slots (z : Position n) (p : Momentum n) :
    (∑ a, flattenCLEquiv n (2 + 1) z a * (p a : ℂ)) =
      ∑ k, ∑ a, z k a * (flatPoint p k a : ℂ) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenCLEquiv_apply, Equiv.symm_apply_apply, flatPoint, flattenCLEquivReal_symm_apply]

private theorem pair_merge (j : Fin (n + 1)) (i : Fin n) (z : Position n) (p : Momentum (n + 1)) :
    (∑ k, ∑ a, z k a * (flatPoint (merge j i p) k a : ℂ)) =
      (∑ k, ∑ a, z k a * (flatPoint p (j.succAbove k) a : ℂ)) +
      ∑ a, z i a * (flatPoint p j a : ℂ) := by
  simp only [flatPoint_merge, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro k _ hki
    simp [hki]

/-- Decompose the flattened position-momentum pairing at an inserted slot. -/
theorem pair_insert (j : Fin (n + 1)) (i : Fin n) (z : Position n) (u : Fin 3 → ℂ)
    (p : Momentum (n + 1)) :
    (∑ a, flattenCLEquiv (n + 1) (2 + 1) (j.insertNth (z i + u) z) a * (p a : ℂ)) =
      (∑ a, flattenCLEquiv n (2 + 1) z a * (merge j i p a : ℂ)) +
      ∑ a, u a * (child j p a : ℂ) := by
  simp only [pair_slots]
  rw [Fin.sum_univ_succAbove _ j, pair_merge]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, child]
  ac_rfl

#check @merge
#print axioms merge
#check @child
#print axioms child
#check @flatPoint_merge
#print axioms flatPoint_merge
#check @mergeSlots
#print axioms mergeSlots
#check @mergeEquiv
#print axioms mergeEquiv
#check @mergeEquiv_apply
#print axioms mergeEquiv_apply
#check @pair_insert
#print axioms pair_insert

end StressTensor.IsingIII.OPE.Buffered.Tube
end
