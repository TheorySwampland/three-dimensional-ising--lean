module

public import UniqueCFT.Entropy.MatrixPinchTrial

/-! A matrix respects a classical record precisely when it commutes
with the individual one-site spin projections of that record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix

variable {U V A B L R : Type*} [Fintype U] [DecidableEq U]

/-- The diagonal projection onto one value of a binary observation. -/
def bitProjection (b : U → Bool) : Matrix U U ℝ :=
  Matrix.diagonal fun i => if b i then 1 else 0

theorem commute_bitProjection_iff (X : Matrix U U ℝ) (b : U → Bool) :
    Commute X (bitProjection b) ↔ ∀ i j, X i j ≠ 0 → b i = b j := by
  constructor
  · intro h i j hij
    have he := Matrix.ext_iff.mpr h.eq i j
    rw [bitProjection, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    cases hi : b i <;> cases hj : b j <;> simp [hi, hj, hij] at he ⊢
    exact hij he.symm
  · intro h
    show X * bitProjection b = bitProjection b * X
    ext i j
    rw [bitProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : X i j = 0
    · simp [hij]
    · rw [h i j hij, mul_comm]

variable [Fintype V] [DecidableEq V] [Fintype L] [Fintype R]

theorem readPair_eq_iff_commute_bits
    (e : U ≃ A × (L → Bool)) (f : V ≃ B × (R → Bool)) (X : Matrix (U × V) (U × V) ℝ) :
    readPair e f X = X ↔
      (∀ l, Commute X (bitProjection fun i => (e i.1).2 l)) ∧
      (∀ r, Commute X (bitProjection fun i => (f i.2).2 r)) := by
  constructor
  · intro h
    have hp (i j : U × V) (hij : X i j ≠ 0) :
        (e i.1).2 = (e j.1).2 ∧ (f i.2).2 = (f j.2).2 := by
      by_contra hn
      refine hij ((Matrix.ext_iff.mpr h i j).symm.trans ?_)
      exact (readPair_apply e f X i.1 j.1 i.2 j.2).trans (ite_eq_right hn)
    exact ⟨fun l => (commute_bitProjection_iff _ _).mpr fun i j hij =>
      congrFun (hp i j hij).1 l, fun r => (commute_bitProjection_iff _ _).mpr fun i j hij =>
      congrFun (hp i j hij).2 r⟩
  · rintro ⟨h₁, h₂⟩
    ext ⟨i,u⟩ ⟨j,v⟩
    rw [readPair_apply]
    by_cases h : X (i,u) (j,v) = 0
    · simp [h]
    refine ite_eq_left ⟨funext fun l => ?_, funext fun r => ?_⟩
    · exact (commute_bitProjection_iff _ _).mp (h₁ l) _ _ h
    · exact (commute_bitProjection_iff _ _).mp (h₂ r) _ _ h

end UniqueCFT.Entropy.Mutual
end
