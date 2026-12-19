module

public import StressTensor.IsingIII.Fluctuation.Locality
public import StressTensor.IsingIII.Covariance.Sum

/-! Exact locality of the stress increments. Each incident elementary
square stays within one lattice step of its anchor in every coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open StressTensor.IsingIII.Covariance

private theorem faceAverage_local {x : Site} {σ τ : SpinConfiguration}
    (h : ∀ z, close x z → spinValue σ z = spinValue τ z) {i j : Fin 3} (hij : i ≠ j) :
    faceAverage σ x i j = faceAverage τ x i j := by
  let u : Site := Pi.single i 1
  let v : Site := Pi.single j 1
  have step (k : Fin 3) : 0 ≤ u k ∧ 0 ≤ v k ∧ u k + v k ≤ 1 := by
    simp only [u, v, Pi.single_apply]
    split_ifs <;> simp_all
  have square (y : Site) (hy : ∀ k, y k ≤ x k ∧ x k ≤ y k + u k + v k) :
      faceDifference σ y i j = faceDifference τ y i j := by
    have corner (z : Site) (hz : ∀ k, y k ≤ z k ∧ z k ≤ y k + u k + v k) :
        spinValue σ z = spinValue τ z := by
      apply h
      intro k
      have hs := step k
      have hx := hy k
      have ht := hz k
      rw [abs_le]
      omega
    unfold faceDifference
    rw [corner y, corner (y + u + v), corner (y + u), corner (y + v)]
    all_goals
      intro k
      have hs := step k
      try simp only [Pi.add_apply]
      omega
  simp only [faceAverage]
  rw [square x, square (x - u), square (x - v), square (x - u - v)]
  all_goals
    intro k
    have hs := step k
    try simp only [Pi.sub_apply]
    omega

private theorem tensor_outside (ℓ : ℝ × ℝ) {p x : Site} {S : Finset Site}
    (hS : inside p S) (hx : ¬near p x) (σ : SpinConfiguration) :
    latticeTensor ℓ (toggle S σ) x = latticeTensor ℓ σ x := by
  have hs (z : Site) (hz : close x z) : spinValue (toggle S σ) z = spinValue σ z := by
    rw [spinValue_toggle, ite_eq_right (outside hS hx hz)]
  have hb (i : Fin 3) : bond (toggle S σ) x i = bond σ x i := by
    have hm : close x (x - Pi.single i 1) := by
      intro k
      simp only [Pi.sub_apply, Pi.single_apply]
      split <;> simp
    unfold bond
    rw [hs _ (close_self _), hs _ (close_step _ _), hs _ hm]
  ext i j
  by_cases hij : i = j
  · simp only [latticeTensor, Matrix.of_apply, ite_eq_left hij, hb]
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij, faceAverage_local hs hij]

/-- A change in one block leaves the stress increment in each separated
block unchanged, uniformly in all other spins. -/
theorem stress_difference (ℓ : ℝ × ℝ) {H : Point 2 → Tensor} {a : ℝ}
    (ha : 0 < a) (hH : IsTensorTest H) {p q : Site} {S U : Finset Site}
    (hpq : apart p q) (hS : inside p S) (hU : inside q U) (σ : SpinConfiguration) :
    stressSum ℓ H a (toggle U σ) - stressSum ℓ H a (toggle S (toggle U σ)) =
      stressSum ℓ H a σ - stressSum ℓ H a (toggle S σ) := by
  obtain ⟨D, hD⟩ := Agreement.finite_tensor ha hH
  simp only [stressSum_eq_sum ℓ hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => local_difference (toggle S) (toggle U)
    (toggle_comm S U) (fun τ => contract (latticeTensor ℓ τ x) (H (latticePoint a x))) ?_ σ
  rcases hpq.disjoint x with hx | hx
  · exact Or.inl fun τ => by rw [tensor_outside ℓ hS hx τ]
  · exact Or.inr fun τ => by rw [tensor_outside ℓ hU hx τ]

end StressTensor.IsingIII.Fluctuation
end
