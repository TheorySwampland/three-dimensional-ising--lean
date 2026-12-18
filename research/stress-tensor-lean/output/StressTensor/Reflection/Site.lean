module

public import StressTensor.Template
public import StressTensor.Sampling

/-! Time reflection of the actual one-ring lattice tensor. A face
containing the time direction reverses orientation. The four-square
average restores the centre of the insertion exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Reflection

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- This is the site map in the positive-time lattice reflection. -/
def mirror (x : Site) : Site := fun i => if i = 0 then -x i else x i

def timeSign : Fin 3 → ℝ := ![-1, 1, 1]

theorem sign_eq (i : Fin 3) : timeSign i = if i = 0 then -1 else 1 := by
  fin_cases i <;> norm_num [timeSign]

theorem mirror_add (x y : Site) : mirror (x + y) = mirror x + mirror y := by
  funext i
  by_cases h : i = 0 <;> simp [mirror, h, add_comm]

theorem mirror_sub (x y : Site) : mirror (x - y) = mirror x - mirror y := by
  funext i
  by_cases h : i = 0 <;> simp [mirror, h, sub_eq_add_neg, add_comm]

theorem mirror_time : mirror (Pi.single 0 1) = -(Pi.single 0 1 : Site) := by
  funext i
  by_cases h : i = 0 <;> simp [mirror, h]

theorem mirror_space {i : Fin 3} (hi : i ≠ 0) :
    mirror (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = 0 <;> simp [mirror, h, Ne.symm hi]

theorem mirror_spin (σ : SpinConfiguration) (x : Site) :
    spinValue (σ ∘ mirror) x = spinValue σ (mirror x) := rfl

theorem mirror_bond (σ : SpinConfiguration) (x : Site) (i : Fin 3) :
    bond (σ ∘ mirror) x i = bond σ (mirror x) i := by
  by_cases hi : i = 0
  · subst i
    simp only [bond, mirror_spin, mirror_add, mirror_sub, mirror_time, sub_neg_eq_add,
      ← sub_eq_add_neg, add_comm (spinValue σ (mirror x - Pi.single 0 1))]
  simp only [bond, mirror_spin, mirror_add, mirror_sub, mirror_space hi]

theorem mirror_face_space (σ : SpinConfiguration) (x : Site) {i j : Fin 3}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    faceDifference (σ ∘ mirror) x i j = faceDifference σ (mirror x) i j := by
  simp only [faceDifference, mirror_spin, mirror_add, mirror_space hi, mirror_space hj]

theorem mirror_face_time (σ : SpinConfiguration) (x : Site) {j : Fin 3} (hj : j ≠ 0) :
    faceDifference (σ ∘ mirror) x 0 j =
      -faceDifference σ (mirror x - Pi.single 0 1) 0 j := by
  simp only [faceDifference, mirror_spin, mirror_add, mirror_time, mirror_space hj,
    ← sub_eq_add_neg, sub_add_cancel, neg_sub]

theorem mirror_average_space (σ : SpinConfiguration) (x : Site) {i j : Fin 3}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    faceAverage (σ ∘ mirror) x i j = faceAverage σ (mirror x) i j := by
  simp only [faceAverage, mirror_face_space σ _ hi hj, mirror_sub, mirror_space hi,
    mirror_space hj]

theorem mirror_average_time (σ : SpinConfiguration) (x : Site) {j : Fin 3} (hj : j ≠ 0) :
    faceAverage (σ ∘ mirror) x 0 j = -faceAverage σ (mirror x) 0 j := by
  simp only [faceAverage, mirror_face_time σ _ hj, mirror_sub, mirror_space hj,
    mirror_time, sub_neg_eq_add, add_sub_cancel_right,
    sub_right_comm (mirror x) (Pi.single j (1 : ℤ)) (Pi.single 0 (1 : ℤ)),
    sub_right_comm (mirror x + Pi.single 0 1) (Pi.single j (1 : ℤ)) (Pi.single 0 (1 : ℤ))]
  ring

theorem mirror_entry (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) (i j : Fin 3) :
    latticeTensor ℓ (σ ∘ mirror) x i j =
      timeSign i * latticeTensor ℓ σ (mirror x) i j * timeSign j := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [latticeTensor, mirror_bond, sign_eq, hi]
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij, sign_eq]
  by_cases hi : i = 0
  · subst i
    have hj := Ne.symm hij
    simp [hj, mirror_average_time σ _ hj, neg_div]
  by_cases hj : j = 0
  · subst j
    rw [average_swap (σ ∘ mirror) x i 0, average_swap σ (mirror x) i 0]
    simp [hi, mirror_average_time σ _ hi, neg_div]
  simp [hi, hj, mirror_average_space σ _ hi hj]

/-- Reflection acts on both matrix indices of every polarization. -/
theorem mirror_contract (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) (A : Tensor) :
    contract A (latticeTensor ℓ (σ ∘ mirror) x) =
      contract (transform (Matrix.diagonal timeSign) A) (latticeTensor ℓ σ (mirror x)) := by
  unfold contract
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mirror_entry, transform, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private theorem step_bounds (i : Fin 3) :
    0 ≤ (Pi.single i 1 : Site) 0 ∧ (Pi.single i 1 : Site) 0 ≤ 1 := by
  by_cases hi : i = 0
  · simp [hi]
  simp [Ne.symm hi]

variable {σ τ : SpinConfiguration}

theorem positive_spin (h : ∀ z : Site, 0 < z 0 → σ z = τ z) (x : Site)
    (hx : 0 < x 0) : spinValue σ x = spinValue τ x := by
  simp only [spinValue, h x hx]

theorem positive_bond (h : ∀ z : Site, 0 < z 0 → σ z = τ z) (x : Site)
    (hx : 1 < x 0) (i : Fin 3) : bond σ x i = bond τ x i := by
  have hi := step_bounds i
  rw [bond, bond, positive_spin h x (by omega),
    positive_spin h (x + Pi.single i 1) (by rw [Pi.add_apply]; omega),
    positive_spin h (x - Pi.single i 1) (by rw [Pi.sub_apply]; omega)]

theorem positive_face (h : ∀ z : Site, 0 < z 0 → σ z = τ z) (x : Site)
    (hx : 0 < x 0) (i j : Fin 3) : faceDifference σ x i j = faceDifference τ x i j := by
  have hi := step_bounds i
  have hj := step_bounds j
  rw [faceDifference, faceDifference, positive_spin h x hx,
    positive_spin h (x + Pi.single i 1 + Pi.single j 1) (by simp only [Pi.add_apply]; omega),
    positive_spin h (x + Pi.single i 1) (by rw [Pi.add_apply]; omega),
    positive_spin h (x + Pi.single j 1) (by rw [Pi.add_apply]; omega)]

theorem positive_average (h : ∀ z : Site, 0 < z 0 → σ z = τ z) (x : Site)
    (hx : 1 < x 0) (i j : Fin 3) (hij : i ≠ j) :
    faceAverage σ x i j = faceAverage τ x i j := by
  have hi := step_bounds i
  have hj := step_bounds j
  have hsplit : (Pi.single i 1 : Site) 0 = 0 ∨ (Pi.single j 1 : Site) 0 = 0 := by
    by_cases h0 : i = 0
    · right
      subst i
      simp [hij]
    exact Or.inl (Pi.single_eq_of_ne (Ne.symm h0) _)
  simp only [faceAverage]
  rw [positive_face h x (by omega),
    positive_face h (x - Pi.single i 1) (by rw [Pi.sub_apply]; omega),
    positive_face h (x - Pi.single j 1) (by rw [Pi.sub_apply]; omega),
    positive_face h (x - Pi.single i 1 - Pi.single j 1) (by simp only [Pi.sub_apply]; omega)]

/-- The centre has one lattice step of clearance from time zero. -/
theorem positive_tensor (ℓ : ℝ × ℝ) (h : ∀ z : Site, 0 < z 0 → σ z = τ z)
    (x : Site) (hx : 1 < x 0) : latticeTensor ℓ σ x = latticeTensor ℓ τ x := by
  ext i j
  by_cases hij : i = j
  · simp only [latticeTensor, Matrix.of_apply, ite_eq_left hij, positive_bond h x hx]
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij, positive_average h x hx i j hij]

end StressTensor.Reflection
end
