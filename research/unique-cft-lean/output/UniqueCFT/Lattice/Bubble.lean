module

public import IsingI.Bubble
public import IsingI.Record.Basic
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The outer half of a cube contributes a fixed fraction of the
critical square bubble. This uses the all-scales square-bubble estimate
and the pointwise MMS lower bound on that same cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Record (bubble bubble_nonneg)

private theorem box_subset {n m : ℕ} (h : n ≤ m) : box n ⊆ box m :=
  fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans h)

/-- The square bubble is nondecreasing in the integer radius. -/
theorem bubble_mono (ν : CriticalState) : Monotone (bubble ν) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (box_subset h)
    (fun x _ _ => sq_nonneg (spinCorrelation ν x))

/-- The lattice annulus has at least the cube of the outer radius in sites. -/
theorem dyadic_annulus_card (n : ℕ) :
    ((2 * n : ℕ) : ℝ) ^ 3 ≤ ((box (2 * n) \ box n).card : ℝ) := by
  have hsub := box_subset (n := n) (m := 2 * n) (by omega)
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
    box_card_cast, box_card_cast, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [show 0 ≤ (n : ℝ) by positivity, sq_nonneg (n : ℝ),
    show 0 ≤ (n : ℝ) ^ 3 by positivity]

/-- Comparing the full bubble with each point of a cube, then summing over
the outer annulus, gives a scale-independent lower bound on the shell share. -/
theorem bubble_shell_share (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      bubble ν (2 * n) ≤ A * (bubble ν (2 * n) - bubble ν n) := by
  obtain ⟨_, C, _, hC, hB⟩ := IsingI.square_bubble ν
  obtain ⟨K, hK, hG⟩ := ν.hasEnergyBound.exists_susceptibility_le_spinCorrelation ν.selectionMMS
  refine ⟨C * K ^ 2, by positivity, fun n hn => ?_⟩
  let m := 2 * n
  let S := box m \ box n
  have hm : 0 < m := by unfold m; omega
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub := box_subset (n := n) (m := m) (by unfold m; omega)
  have hpoint (x : Site) (hx : x ∈ S) :
      bubble ν m ≤ (m : ℝ) ^ 3 * (C * K ^ 2) * spinCorrelation ν x ^ 2 := by
    have h := hG m hm x (Finset.mem_sdiff.mp hx).1
    calc
      _ ≤ C * boxSusceptibility ν m ^ 2 / (m : ℝ) ^ 3 := (hB m hm).2
      _ ≤ C * (K * (m : ℝ) ^ 3 * spinCorrelation ν x) ^ 2 / (m : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ν.boxSusceptibility_pos m).le h _) hC.le) (by positivity)
      _ = _ := by field_simp
  have hsum : ∑ x ∈ S, spinCorrelation ν x ^ 2 = bubble ν m - bubble ν n :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  apply le_of_mul_le_mul_left _ (pow_pos hmp 3)
  calc
    _ ≤ (S.card : ℝ) * bubble ν m :=
      mul_le_mul_of_nonneg_right (dyadic_annulus_card n) (bubble_nonneg ν m)
    _ = ∑ _x ∈ S, bubble ν m := by simp
    _ ≤ ∑ x ∈ S, (m : ℝ) ^ 3 * (C * K ^ 2) * spinCorrelation ν x ^ 2 :=
      Finset.sum_le_sum hpoint
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_assoc]

/-- The bubble gains a uniform factor strictly greater than one at every
doubling of a positive integer radius. -/
theorem bubble_doubling (ν : CriticalState) :
    ∃ L : ℝ, 1 < L ∧ ∀ n : ℕ, 1 ≤ n → L * bubble ν n ≤ bubble ν (2 * n) := by
  obtain ⟨A, hA, h⟩ := bubble_shell_share ν
  refine ⟨1 + A⁻¹, lt_add_of_pos_right _ (inv_pos.mpr hA), fun n hn => ?_⟩
  have hu := (bubble_mono ν (show n ≤ 2*n by omega)).trans (h n hn)
  have hd := (inv_mul_le_iff₀ hA).mpr hu
  rw [add_mul, one_mul]
  linarith only [hd]

end UniqueCFT.TwoPoint
end
