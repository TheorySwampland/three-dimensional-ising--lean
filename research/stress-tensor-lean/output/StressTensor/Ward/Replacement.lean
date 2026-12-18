module

public import StressTensor.Ward.Product

/-! Changing a detector in each slot is bounded by the sum of terms
with exactly one changed detector. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)

variable {ν : CriticalState} {D : Finset Site} {s m : ℕ}
  {v w : Fin m → Site → ℝ} {A B : ℝ}

def markedCost (m : ℕ) (B : ℝ) := Real.sqrt (readoutCost m) * B^(m-1)

def replacementCost (m : ℕ) (B : ℝ) := m * markedCost m B

theorem marked_bound (hs : 0 < s) (i : Fin m)
    (hi : Leg ν D s (m+1) (v i) A) (hv : ∀ j, j ≠ i → Leg ν D s (m+1) (v j) B) :
    L2Bound (ν.val.toMeasure.prod (noise D)) (probes D (Affine.strength ν s) v)
      (markedCost m B * A) := by
  let u (j : Fin m) := if j=i then A else B
  have hh (j : Fin m) : Leg ν D s (m+1) (v j) (u j) := by
    by_cases hj : j=i
    · subst j
      simpa only [u,ite_eq_left rfl] using hi
    simpa only [u,ite_eq_right hj] using hv j hj
  have he : (∏ j, u j) = A * B^(m-1) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
      show u i = A from ite_eq_left rfl,
      Finset.prod_congr rfl (show ∀ j ∈ Finset.univ.erase i, u j = B from
        fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  refine (probes_bound hs hh).mono (le_of_eq ?_)
  rw [he,markedCost]
  ring

theorem replacement_bound (hs : 0 < s)
    (hv : ∀ i, Leg ν D s (m+1) (v i) B)
    (hw : ∀ i, Leg ν D s (m+1) (w i) B)
    (he : ∀ i, Leg ν D s (m+1) (v i - w i) A) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (fun x => probes D (Affine.strength ν s) v x - probes D (Affine.strength ν s) w x)
      (replacementCost m B * A) := by
  have hh (i : Fin m) :
      L2Bound (ν.val.toMeasure.prod (noise D))
        (probes D (Affine.strength ν s) (changed v w i)) (markedCost m B * A) := by
    apply marked_bound hs i
    · simpa only [changed,ite_eq_left rfl,ite_true] using he i
    intro j hj
    simp only [changed,ite_eq_right hj,blend]
    split
    · exact hv j
    exact hw j
  have hsum := L2Bound.sum Finset.univ fun i _ => hh i
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hsum
  exact hsum.congr (.of_forall fun x =>
    (observed_difference v w D (Affine.strength ν s) x.1 x.2).symm)

end StressTensor.Ward
end
