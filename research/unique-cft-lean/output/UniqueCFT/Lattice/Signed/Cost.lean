module

public import UniqueCFT.Lattice.Signed.Distance
public import UniqueCFT.Lattice.Signed.Barrier
public import UniqueCFT.Lattice.Signed.Parity

/-!
# Covariance costs on the intermediate shells

One copy of the magnetic amplitude controls all signed pairs. The
spin-even error uses its square. The same constants work at all
sufficiently separated radii, with no restriction on the test lists.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing MeasureTheory Filter IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Bounds for the enlarged pair of finite regions. -/
structure ShellMix (ν : CriticalState) (n m : ℕ) (C d : ℝ) : Prop where
  constant : 0 < C
  positive : 0 < d
  near : 0 < n
  room : 3*n ≤ m
  ordinary : ∀ {F H}, SpinLocal (box (3*n)) F → SpinLocal (far m) H →
    |spinCov ν F H| ≤ C * d * spinL1 ν F * spinL1 ν H
  even : ∀ {F H}, SpinLocal (box (3*n)) F → SpinLocal (far m) H →
    (∀ σ, F (fun i => !σ i) = F σ) →
    |spinCov ν F H| ≤ C * d^2 * spinL1 ν F * spinL1 ν H

private theorem cost_pair {C D : ℝ} (h : C ≤ D) (ν : CriticalState)
    (F H : SpinConfiguration → ℝ) :
    C * spinL1 ν F * spinL1 ν H ≤ D * spinL1 ν F * spinL1 ν H :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (spinL1_nonneg ν F))
    (spinL1_nonneg ν H)

theorem exists_shellMix (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun j => (m j:ℝ) / n j) atTop atTop →
      ∀ᶠ j in atTop, ShellMix ν (n j) (m j) C (amplitude ν (n j) (m j)) := by
  obtain ⟨b,B,_,hB,h⟩ := exists_unrestricted_exterior ν
  obtain ⟨a,A,_,hA,k⟩ := exists_even_exterior ν
  let C := max (B*27) (A*27^2)
  have hC : 0 < C := (show 0 < B*27 by positivity).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n m hn hm
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    eventually_multiple hn hm (6*b),eventually_multiple hn hm (6*a),
    eventually_multiple hn hm 3] with j hj h₁ h₂ h₃
  have h₄ : b * (3*n j) ≤ m j/2 := by
    rw [show 6*b*n j = 2*(b*(3*n j)) by ring] at h₁
    omega
  have h₅ : a * (3*n j) ≤ m j/2 := by
    rw [show 6*a*n j = 2*(a*(3*n j)) by ring] at h₂
    omega
  have hs (i : Site) (hi : i ∈ box (3*n j)) : latticeRadius (i-0) ≤ 3*n j := by
    rw [sub_zero]
    exact mem_box_iff_latticeRadius_le.mp hi
  have ht (i : Site) (hi : i ∈ far (m j)) : m j/2 ≤ latticeRadius (i-0) := by
    rw [sub_zero]
    exact (mem_far.mp hi).2
  have hd := amplitude_pos ν hj (by omega : 0 < m j)
  have hcost := amplitude_shift ν hj (by omega : 2 ≤ m j)
  refine ⟨hC,hd,hj,h₃,?_,?_⟩
  · intro F H lf lh
    have hu := h 0 _ _ (by omega) h₄ _ _ hs ht F H lf lh 0 (.inl rfl)
    rw [spin_mixing_iff ν lf lh,Real.rpow_zero,mul_one] at hu
    refine le_trans hu (cost_pair ?_ ν F H)
    calc
      _ ≤ B * (27 * amplitude ν (n j) (m j)) := mul_le_mul_of_nonneg_left hcost hB.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
  · intro F H lf lh he
    have hu := k 0 _ _ (by omega) h₅ _ _ hs ht F H lf lh he
    refine le_trans hu (cost_pair ?_ ν F H)
    rw [← amplitude_sq ν (by omega : 0 < 3*n j) (by omega : 0 < m j/2)]
    have hu' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hcost 2) hA.le
    rw [mul_pow,← mul_assoc] at hu'
    exact hu'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end UniqueCFT.SignedPivot
end
