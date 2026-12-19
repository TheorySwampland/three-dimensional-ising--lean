module

public import StressTensor.IsingIII.Fluctuation.CoeffPair
public import StressTensor.Template

/-! The exact support of each mixed spin difference in a single stencil.
Only the two endpoints of an axial edge or the four corners of a face
can contribute, with both orders of the face directions counted. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

namespace Coeff

/-- Scalar Kronecker delta on lattice sites. -/
def hit (z x : Site) : ℝ := if z = x then 1 else 0

private theorem step_eq {k i : Fin 3} :
    (Pi.single k 1 : Site) = Pi.single i 1 ↔ k = i := by
  constructor
  · intro h
    by_contra hki
    have := congrFun h k
    simp [hki] at this
  · rintro rfl
    rfl

private theorem pair_eq {k l i j : Fin 3} :
    (Pi.single k 1 + Pi.single l 1 : Site) = Pi.single i 1 + Pi.single j 1 ↔
      (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  constructor
  · intro h
    by_cases hki : k = i
    · subst k
      exact Or.inl ⟨rfl, step_eq.mp (add_left_cancel h)⟩
    have hli : l = i := by
      by_contra hli
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.single_apply, Ne.symm hki, Ne.symm hli, ite_false,
        ite_true] at hi
      split at hi <;> omega
    subst l
    rw [add_comm] at h
    exact Or.inr ⟨step_eq.mp (add_left_cancel h), rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact add_comm _ _

private theorem bond_as_pairs (τ : SpinConfiguration) (z : Site) (k : Fin 3) :
    bond τ z k = (spinValue τ z * spinValue τ (z + Pi.single k 1) +
      spinValue τ (z - Pi.single k 1) * spinValue τ z) / 2 := by
  unfold bond
  ring

variable (x z : Site) (i j k l : Fin 3) (σ : SpinConfiguration)

theorem bond_axis :
    mixed (fun τ => bond τ z k) x (x + Pi.single i 1) σ =
      if k = i then 2 * spinValue σ x * spinValue σ (x + Pi.single i 1) *
        (hit z x + hit z (x + Pi.single i 1)) else 0 := by
  have hxy : degree x < degree (x + Pi.single i 1) := by rw [degree_add]; omega
  have h₁ : z = x ∧ z + Pi.single k 1 = x + Pi.single i 1 ↔ k = i ∧ z = x := by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨step_eq.mp (add_left_cancel h), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  have h₂ : z - Pi.single k 1 = x ∧ z = x + Pi.single i 1 ↔
      k = i ∧ z = x + Pi.single i 1 := by
    rw [sub_eq_iff_eq_add]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨step_eq.mp (add_left_cancel h.symm), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp only [bond_as_pairs, mixed_div, mixed_add]
  rw [ascending σ hxy (by rw [degree_add]; omega),
      ascending σ hxy (by rw [degree_sub]; omega)]
  simp only [h₁, h₂]
  by_cases h : k = i
  · simp only [h, true_and, ite_true, hit]
    split_ifs <;> ring
  · simp [h]

theorem bond_face :
    mixed (fun τ => bond τ z k) x (x + Pi.single i 1 + Pi.single j 1) σ = 0 := by
  have hxy : degree x < degree (x + Pi.single i 1 + Pi.single j 1) := by
    simp only [degree_add]
    omega
  simp only [bond_as_pairs, mixed_div, mixed_add]
  rw [absent σ hxy (by rw [degree_add]; omega) (by simp only [degree_add]; omega),
    absent σ hxy (by rw [degree_sub]; omega) (by simp only [degree_add, degree_sub]; omega)]
  simp

private theorem square_axis :
    mixed (fun τ => faceDifference τ z k l) x (x + Pi.single i 1) σ = 0 := by
  have hxy : degree x < degree (x + Pi.single i 1) := by rw [degree_add]; omega
  simp only [faceDifference, mixed_sub]
  rw [absent σ hxy (by simp only [degree_add]; omega) (by simp only [degree_add]; omega),
      absent σ hxy (by simp only [degree_add]; omega) (by simp only [degree_add]; omega),
      sub_zero]

private theorem square_face :
    mixed (fun τ => faceDifference τ z k l) x (x + Pi.single i 1 + Pi.single j 1) σ =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then
        4 * spinValue σ x * spinValue σ (x + Pi.single i 1 + Pi.single j 1) * hit z x
      else 0 := by
  have hxy : degree x < degree (x + Pi.single i 1 + Pi.single j 1) := by
    simp only [degree_add]
    omega
  have hm : z = x ∧ z + Pi.single k 1 + Pi.single l 1 =
      x + Pi.single i 1 + Pi.single j 1 ↔
      ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧ z = x := by
    rw [add_assoc, add_assoc x]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨pair_eq.mp (add_left_cancel h), rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, congrArg (z + ·) (pair_eq.mpr h)⟩
  simp only [faceDifference, mixed_sub]
  rw [ascending σ hxy (by simp only [degree_add]; omega),
      absent σ hxy (by simp only [degree_add]; omega) (by simp only [degree_add]; omega),
      sub_zero]
  simp only [hm, ite_and, hit, mul_ite, mul_one, mul_zero]

theorem average_axis :
    mixed (fun τ => faceAverage τ z k l) x (x + Pi.single i 1) σ = 0 := by
  simp only [faceAverage, mixed_div, mixed_add, square_axis, add_zero, zero_div]

/-- The four possible anchors of the positive face diagonal. -/
def corners (z x : Site) (i j : Fin 3) : ℝ :=
  hit z x + hit z (x + Pi.single i 1) + hit z (x + Pi.single j 1) +
    hit z (x + Pi.single i 1 + Pi.single j 1)

private theorem hit_sub (w : Site) : hit (z - w) x = hit z (x + w) := by
  simp only [hit, sub_eq_iff_eq_add]

theorem average_face :
    mixed (fun τ => faceAverage τ z k l) x (x + Pi.single i 1 + Pi.single j 1) σ =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then
        spinValue σ x * spinValue σ (x + Pi.single i 1 + Pi.single j 1) * corners z x i j
      else 0 := by
  simp only [faceAverage, mixed_div, mixed_add, square_face]
  split
  next h =>
    simp only [hit_sub, corners]
    rcases h with ⟨hk,hl⟩ | ⟨hk,hl⟩ <;> subst k <;> subst l
    · rw [add_right_comm x (Pi.single j 1) (Pi.single i 1)]
      ring
    · ring
  next _ => simp

end Coeff

end StressTensor.IsingIII.Fluctuation
end
