module

public import StressTensor.Affine.Edge.Row
public import StressTensor.Affine.Edge.Signed

/-! Sparse unions of planes. The number of planes is independent of the
number of spins in each plane. All bounds hold for arbitrary subsets. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open MeasureTheory QFTModel.Ising3D
open UniqueCFT UniqueCFT.Overlap UniqueCFT.Sharp UniqueCFT.Observation.Signal UniqueCFT.Entropy
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius spinCorrelation axialCorrelation)

variable {ν : CriticalState} {D T : Finset Site} {d : Fin 3} {L : ℕ} {s C B a : ℝ}

def RowControl (ν : CriticalState) (C : ℝ) : Prop :=
  0 < C ∧ ∀ s : ℝ, 1 ≤ s →
    ∀ (T : Finset Site) (d : Fin 3), Planar d T → ∀ o : Site,
    (∀ j ∈ T, (latticeRadius (j - o) : ℝ) ≤ s) →
    (∑ j ∈ T, spinCorrelation ν (j-o)) ≤ C * s ^ 2 * axialCorrelation ν ⌊s⌋₊

theorem exists_row_control (ν : CriticalState) : ∃ C, RowControl ν C := plane_row ν

def Sparse (d : Fin 3) (L : ℕ) (T : Finset Site) : Prop :=
  ∃ H : Finset ℤ, H.card ≤ L ∧ ∀ j ∈ T, j d ∈ H

def Diameter (s : ℝ) (T : Finset Site) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, (latticeRadius (j-i) : ℝ) ≤ s

private theorem planar_sum (ht : Sparse d L T) (f : Site → ℝ)
    {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ U : Finset Site, U ⊆ T → Planar d U → (∑ j ∈ U, f j) ≤ A) :
    (∑ j ∈ T, f j) ≤ L * A := by
  obtain ⟨H, hL, hH⟩ := ht
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => i d) hH f]
  calc
    _ ≤ ∑ _z ∈ H, A := by
      refine Finset.sum_le_sum fun z _ => hb _ (Finset.filter_subset _ _) ?_
      exact fun i hi j hj => (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    _ = (H.card:ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) ha

theorem Sparse.card_le (ht : Sparse d L T) (hs : 1 ≤ s) (hd : Diameter s T) :
    (T.card : ℝ) ≤ L * (9 * s^2) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have h := planar_sum ht (fun _ => 1) (A := 9 * s^2) (by positivity)
  have hl : (1 : ℕ) ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
  have hr : (∑ _j ∈ T, (1:ℝ)) ≤ L * (9 * s^2) := by
    refine h fun U hu hp => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (planar_card hp o hl (fun j hj => Nat.le_floor (hd o ho j (hu hj)))).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hs)) 2)
        (by norm_num))
  simpa using hr

theorem Sparse.row (ht : Sparse d L T) (hs : 1 ≤ s) (hd : Diameter s T)
    (hc : RowControl ν C) (o : Site) (ho : o ∈ T) :
    (∑ j ∈ T, spinCorrelation ν (j-o)) ≤ L * (C * s^2 * axialCorrelation ν ⌊s⌋₊) :=
  planar_sum ht _ (mul_nonneg (mul_nonneg hc.1.le (sq_nonneg _)) (axial_pos ν s).le)
    (fun U hu hp => hc.2 s hs U d hp o (fun j hj => hd o ho j (hu hj)))

/-- The absolute envelope of an arbitrary signed boundary reading. -/
theorem Sparse.variance (ht : Sparse d L T) (hs : 1 ≤ s) (hd : Diameter s T)
    (hc : RowControl ν C) (B : ℝ) :
    (∫ σ, smear T (fun _ => B) σ ^ 2 ∂ν.val.toMeasure) ≤
      9 * C * (L : ℝ)^2 * B^2 * s^4 * axialCorrelation ν ⌊s⌋₊ := by
  unfold smear
  rw [spin_sum_square]
  have hp := hc.1
  have hv := axial_pos ν s
  calc
    _ ≤ ∑ _i ∈ T, B^2 * (L * (C * s^2 * axialCorrelation ν ⌊s⌋₊)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.mul_sum, ← sq]
      exact mul_le_mul_of_nonneg_left (ht.row hs hd hc i hi) (sq_nonneg _)
    _ = (T.card:ℝ) * (B^2 * (L * (C * s^2 * axialCorrelation ν ⌊s⌋₊))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (ht.card_le hs hd) (by positivity)).trans_eq (by ring)

theorem Sparse.proxy (ht : Sparse d L T) (hs : 1 ≤ s) (hd : Diameter s T)
    (hc : RowControl ν C) {w : Site → ℝ} (X : State D → ℝ)
    (hr : ∀ σ, X (readPattern (stencil D) σ) = smear T w σ)
    (hw : ∀ i ∈ T, |w i| ≤ B) (ha : 0 ≤ a)
    (hv : 9 * C * (L : ℝ)^2 * B^2 * s^4 * axialCorrelation ν ⌊s⌋₊ ≤ a ^ 2) :
    Subgaussian (prior ν D) X a :=
  subgaussian ν X hr (W := fun _ => B) hw ha ((ht.variance hs hd hc B).trans hv)

end StressTensor.Affine.Edge
end
