module

public import StressTensor.Ward.Lone
public import StressTensor.Ward.DifferenceBound

/-! After a first telescope retain exactly the term with all other
legs exterior. A second telescope contains either a zero detector or
two distinct close detectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)

variable {ν : CriticalState} {D : Finset Site} {s m : ℕ}
  {v w : Fin m → Site → ℝ} {A B : ℝ}

def alone (v w : Fin m → Site → ℝ) (i j : Fin m) := if j=i then v i - w i else w j

def doubleCost (m : ℕ) (B : ℝ) := Real.sqrt (readoutCost m) * B^(m-2)

theorem double_bound (hs : 0 < s) (i j : Fin m) (hne : j ≠ i)
    (hi : Leg ν D s (m+1) (v i) A) (hj : Leg ν D s (m+1) (v j) A)
    (hv : ∀ l, l ≠ i → l ≠ j → Leg ν D s (m+1) (v l) B) :
    L2Bound (ν.val.toMeasure.prod (noise D)) (probes D (Affine.strength ν s) v)
      (doubleCost m B * A^2) := by
  let u (l : Fin m) := if l=i ∨ l=j then A else B
  have hh (l : Fin m) : Leg ν D s (m+1) (v l) (u l) := by
    by_cases hl : l=i
    · subst l
      simpa [u] using hi
    by_cases hj' : l=j
    · subst l
      simpa [u] using hj
    simpa [u,hl,hj'] using hv l hl hj'
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have he : (∏ l, u l) = A * (A * B^(m-2)) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ u hj',show u i = A by simp [u],show u j = A by simp [u]]
    have hS (l : Fin m) (hl : l ∈ (Finset.univ.erase i).erase j) : u l = B :=
      ite_eq_right (not_or.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,
        (Finset.mem_erase.mp hl).1⟩)
    rw [Finset.prod_congr rfl hS,Finset.prod_const, Finset.card_erase_of_mem hj',
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub]
  refine (probes_bound hs hh).mono (le_of_eq ?_)
  rw [he,doubleCost]
  ring

theorem probes_zero (D : Finset Site) (b : Site → ℝ) (j : Fin m) (hj : v j = 0) :
    probes D b v = fun _ => 0 := by
  let q := fun i => detector D b (v i)
  have he : q j = 0 := by ext; simp [q,hj]
  funext x
  have hp := polynomial_slot (q := q) (r := q) (u := q) (Finset.mem_univ j)
    (fun _ _ => rfl) (fun _ _ => rfl) (by rw [sub_self,he]) (x.2.1 + Affine.rawSignal D b x.1)
  rw [sub_self] at hp
  exact hp.symm

theorem second_change (hs : 0 < s) (hB : 0 < B)
    (hv : ∀ i, Leg ν D s (m+1) (v i) B) (hw : ∀ i, Leg ν D s (m+1) (w i) B)
    (he : ∀ i, Leg ν D s (m+1) (v i - w i) A)
    (i j : Fin m) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (probes D (Affine.strength ν s) (changed (changed v w i) (alone v w i) j))
      (doubleCost m B * A^2) := by
  let V := changed (changed v w i) (alone v w i) j
  by_cases h : j.val < i.val
  · have hne : j ≠ i := by omega
    apply double_bound hs i j hne
    · have hi : V i = v i - w i := by
        simp [V,changed,alone,blend,Ne.symm hne]
      unfold V at hi
      rw [hi]
      exact he i
    · have hj : V j = v j - w j := by simp [V,changed,alone,blend,hne,h]
      unfold V at hj
      rw [hj]
      exact he j
    intro l hli hlj
    simp only [changed,alone,blend,ite_eq_right hli,ite_eq_right hlj]
    split
    · split
      · exact hv l
      exact hw l
    exact hw l
  have hj : V j = 0 := by simp [V,changed,alone,blend,h]
  rw [probes_zero D _ j hj]
  exact (L2Bound.zero _).mono (by unfold doubleCost; positivity)

theorem two_leg_error (hs : 0 < s) (hB : 0 < B)
    (hv : ∀ i, Leg ν D s (m+1) (v i) B) (hw : ∀ i, Leg ν D s (m+1) (w i) B)
    (he : ∀ i, Leg ν D s (m+1) (v i - w i) A) (i : Fin m) :
    L2Bound (ν.val.toMeasure.prod (noise D)) (fun p =>
      probes D (Affine.strength ν s) (changed v w i) p -
        probes D (Affine.strength ν s) (alone v w i) p)
      (m * (doubleCost m B * A^2)) := by
  have h := L2Bound.sum Finset.univ fun j _ => second_change hs hB hv hw he i j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.congr (.of_forall fun x =>
    (observed_difference _ _ D (Affine.strength ν s) x.1 x.2).symm)

end StressTensor.Ward
end
