module

public import StressTensor.Ward.Double

/-! Deterministic single-center estimate. With t the first radius
outside the local domain, all terms with at least two local legs have
a quadratic gain in the local window size. The single noise leg is kept
signed until paired with all exterior spins. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (CouplingSpace spinLaw noisy strength)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Contact (reading)

variable {ν : CriticalState} {D E : Finset Site} {s m t : ℕ} {o : Site}
    {v : Fin m → Site → ℝ} {P C B a : ℝ} {A : Tensor}

def solo (ν : CriticalState) (D E : Finset Site) (s : ℕ) (o : Site) (A : Tensor)
    (v : Fin m → Site → ℝ) (t : ℕ) (i : Fin m) :=
  ∫ σ, noiseLeg ν E s o A (v i) σ *
    (∏ j ∈ Finset.univ.erase i, reading D (farWeight o t (v j)) σ) ∂ν.val.toMeasure

def crowded (m : ℕ) (B C : ℝ) := m * ((B+B) * (m * (doubleCost m C * C^2)))

theorem deviation_alone (hd : E ⊆ D) (hs : 0 < s)
    (hE : ∀ x, x ∈ E ↔ latticeRadius (x-o) < t) (i : Fin m) :
    deviation ν hd s o A (alone v (outside o t v) i) = solo ν D E s o A v t i := by
  let w := alone v (outside o t v) i
  have hi : ∀ x ∈ D, x ∉ E → w i x = 0 := by
    intro x _ hx
    have he := le_of_not_gt (fun h => hx ((hE x).mpr h))
    simp [w,alone,outside,farWeight,he]
  have hj : ∀ j, j ≠ i → ∀ x ∈ E, w j x = 0 := by
    intro j hj x hx
    simp [w,alone,outside,farWeight,hj,not_le.mpr ((hE x).mp hx)]
  have he : detector E (strength ν s) (w i) = detector E (strength ν s) (v i) := by
    ext x
    simp [w,alone,outside,farWeight,not_le.mpr ((hE x.val).mp x.property)]
  refine (deviation_lone ν hd hs o A w i hi hj).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  congr 1
  · simp only [noiseLeg,he]
  refine Finset.prod_congr rfl fun j h => ?_
  simp only [w,alone,ite_eq_right (Finset.mem_erase.mp h).1,outside]

theorem deviation_bound (hd : E ⊆ D) (hs : 0 < s)
    (hE : ∀ x, x ∈ E ↔ latticeRadius (x-o) < t)
    (hst : s ≤ t) (hu : a*t ≤ 1)
    (hn : L2Bound (spinLaw ν E) (fun p => noisy ν E s o A p.1 p.2) B)
    (h : Envelope ν D s (m+1) a P C)
    (hv : ∀ i x, x ∈ D → |v i x| ≤ P) :
    |deviation ν hd s o A v| ≤
      crowded m B C * ((a*t)^(9/4:ℝ))^2 + ∑ i, |solo ν D E s o A v t i| := by
  let w := outside o t v
  let L := (B+B) * (m * (doubleCost m C * (C * (a*t)^(9/4:ℝ))^2))
  have he (i : Fin m) : Leg ν D s (m+1) (v i - w i) (C * (a*t)^(9/4:ℝ)) := by
    simpa only [outside_zero] using
      outside_error h hv o hst hu (Nat.zero_le _) (show t ≤ 2*t by omega) i
  have hh (i : Fin m) :
      |deviation ν hd s o A (changed v w i) - deviation ν hd s o A (alone v w i)| ≤ L := by
    have h₂ := two_leg_error hs h.positive (fun i => h.full _ (hv i))
      (outside_legs h hv o t) he i
    let U := centeredNoise ν hd s o A
    have hp := centeredNoise_bound ν hd s o A hn
    have hi (f : Fin m → Site → ℝ) :
        Integrable (fun p => U p * probes D (strength ν s) f p) (spinLaw ν D) :=
      hp.memLp.integrable_mul (probes_l2 ν D _ _)
    rw [deviation,deviation,← integral_sub (hi _) (hi _)]
    simp only [← mul_sub]
    exact Local.pair_l2 hp h₂
  have hz : deviation ν hd s o A w = 0 := by
    refine deviation_exterior ν hd s o A hs w ?_
    intro i x hx
    simp [w,outside,farWeight,not_le.mpr ((hE x).mp hx)]
  have hsum := deviation_difference ν hd s o A v w
  rw [hz,sub_zero] at hsum
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin m) : |deviation ν hd s o A (changed v w i)| ≤
      L + |solo ν D E s o A v t i| := by
    have ht := add_le_add_left (hh i) |deviation ν hd s o A (alone v w i)|
    rw [show deviation ν hd s o A (alone v w i) = _ from deviation_alone hd hs hE i] at ht
    refine le_trans ?_ ht
    simpa only [sub_zero] using abs_sub_le (deviation ν hd s o A (changed v w i))
      (solo ν D E s o A v t i) 0
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold L crowded
  ring

end StressTensor.Ward
end
