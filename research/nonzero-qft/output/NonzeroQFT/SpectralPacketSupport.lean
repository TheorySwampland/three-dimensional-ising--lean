module

public import NonzeroQFT.HankelNormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Uniform positive-side support after a normal delay, including shifts within the mirror. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set

/-- A reflection-reversed vector of positive height for a linear mirror level. -/
structure PacketNormal (m : FieldMirror) (v : Point 2) : Prop where
  reflected : m.reflect v = -v
  level_add : ∀ x y, m.level (x + y) = m.level x + m.level y
  level_smul : ∀ (t : ℝ) x, m.level (t • x) = t * m.level x
  level_reflect : ∀ x, m.level (m.reflect x) = -m.level x
  positive : 0 < m.level v

theorem PacketNormal.level_neg {m : FieldMirror} {v : Point 2}
    (h : PacketNormal m v) (x : Point 2) : m.level (-x) = -m.level x := by
  simpa using h.level_smul (-1) x

theorem PacketNormal.level_sub {m : FieldMirror} {v : Point 2}
    (h : PacketNormal m v) (x y : Point 2) : m.level (x - y) = m.level x - m.level y := by
  simp [sub_eq_add_neg, h.level_add, h.level_neg]

theorem PacketNormal.level_eq_zero_of_fixed {m : FieldMirror} {v : Point 2}
    (h : PacketNormal m v) {y : Point 2} (hy : m.reflect y = y) : m.level y = 0 := by
  have heq := h.level_reflect y
  rw [hy] at heq
  linarith

theorem PacketNormal.isForwardNormal {m : FieldMirror} {v : Point 2}
    (h : PacketNormal m v) : IsForwardNormal m v := by
  refine ⟨h.reflected, fun t ht x hx => ?_⟩
  rw [h.level_sub, h.level_smul]
  exact sub_nonpos.mpr (hx.trans (mul_nonneg ht h.positive.le))

/-- Reversing the chosen half-space reverses the normal. -/
theorem PacketNormal.opposite {m : FieldMirror} {v : Point 2} (h : PacketNormal m v) :
    PacketNormal m.opposite (-v) := by
  refine ⟨by simpa [FieldMirror.opposite] using congrArg Neg.neg h.reflected, ?_, ?_, ?_, ?_⟩
  · intro x y
    change -m.level (x + y) = -m.level x + -m.level y
    rw [h.level_add]
    ring
  · intro t x
    simp [FieldMirror.opposite, h.level_smul]
  · intro x
    simp [FieldMirror.opposite, h.level_reflect]
  · simpa [FieldMirror.opposite, h.level_neg] using h.positive

/-- A single delay places all smearing functions in the open half-space, uniformly in the
tangential shift and any further nonnegative normal shift. -/
theorem PacketNormal.exists_support_delay {m : FieldMirror} {v : Point 2}
    (h : PacketNormal m v) {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ}
    (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (hF : ∀ g i j, HasCompactSupport (F g i j : Point 2 → ℝ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ g i j s, 0 ≤ s → ∀ y, m.reflect y = y →
      ∀ x, m.level x ≤ 0 → shiftProbe ((A / 2 + s) • v + y) (F g i j) x = 0 := by
  let K : Set (Point 2) := ⋃ g, ⋃ i, ⋃ j, tsupport (F g i j : Point 2 → ℝ)
  have hK : IsCompact K := isCompact_iUnion fun g => isCompact_iUnion fun i =>
    isCompact_iUnion fun j => hF g i j
  obtain ⟨L, hL⟩ := (hK.image m.continuous_level).bddBelow
  let b : ℝ := (max 0 (-L) + 1) / m.level v
  have hb : 0 < b := div_pos (by linarith [le_max_left (0 : ℝ) (-L)]) h.positive
  have hbv : b * m.level v = max 0 (-L) + 1 := div_mul_cancel₀ _ h.positive.ne'
  refine ⟨2 * b, mul_pos (by norm_num) hb, fun g i j s hs y hy x hx => ?_⟩
  have hhalf : 2 * b / 2 = b := by ring
  rw [hhalf, shiftProbe_apply]
  apply image_eq_zero_of_notMem_tsupport
  intro hxK
  have hbound : L ≤ m.level (x - ((b + s) • v + y)) :=
    hL (mem_image_of_mem _ (mem_iUnion.2 ⟨g, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hxK⟩⟩⟩))
  rw [h.level_sub, h.level_add, h.level_smul, h.level_eq_zero_of_fixed hy,
    add_mul, hbv] at hbound
  linarith [le_max_right (0 : ℝ) (-L), mul_nonneg hs h.positive.le]

/-- The coordinate vector normal to the physical plane `x i = 0`. -/
theorem coordinate_packetNormal (i : Fin 3) :
    PacketNormal (coordinateFieldMirror i) (Pi.single i 1) := by
  refine ⟨(coordinate_isForwardNormal i).reflected, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro x
    simp [coordinateFieldMirror]
  · simp [coordinateFieldMirror]

/-- The Euclidean unit normal pointing to the side `x i > x j`. -/
theorem diagonal_packetNormal (i j : Fin 3) (hij : i ≠ j) :
    PacketNormal (diagonalFieldMirror i j hij)
      ((Real.sqrt 2)⁻¹ • (Pi.single i 1 - Pi.single j 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, (diagonal_isForwardNormal i j hij).reflected, smul_neg]
  · intro x y
    simp [diagonalFieldMirror]
    ring
  · intro t x
    simp [diagonalFieldMirror]
    ring
  · intro x
    change x (Equiv.swap i j i) - x (Equiv.swap i j j) = -(x i - x j)
    simp
  · simp [diagonalFieldMirror, hij, hij.symm]

/-- The Euclidean unit normal pointing to the side `x i + x j > 0`. -/
theorem negativeDiagonal_packetNormal (i j : Fin 3) (hij : i ≠ j) :
    PacketNormal (negativeDiagonalFieldMirror i j hij)
      ((Real.sqrt 2)⁻¹ • (Pi.single i 1 + Pi.single j 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, (negativeDiagonal_isForwardNormal i j hij).reflected, smul_neg]
  · intro x y
    simp [negativeDiagonalFieldMirror]
    ring
  · intro t x
    simp [negativeDiagonalFieldMirror]
    ring
  · intro x
    have hswap (z : Point 2) (k : Fin 3) :
        (diagonalFieldMirror i j hij).reflect z k = z (Equiv.swap i j k) := rfl
    simp [negativeDiagonalFieldMirror, ContinuousLinearEquiv.trans_apply, hswap,
      coordinateFieldMirror, hij]
  · simp [negativeDiagonalFieldMirror, hij, hij.symm]

theorem coordinate_packetNormal_norm (i : Fin 3) :
    ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one]

theorem diagonal_packetNormal_norm (i j : Fin 3) (hij : i ≠ j) :
    ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ •
      (Pi.single i 1 - Pi.single j 1) : Point 2) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, PiLp.toLp_apply, Pi.single_apply, inv_pow, Real.sq_sqrt] at *

theorem negativeDiagonal_packetNormal_norm (i j : Fin 3) (hij : i ≠ j) :
    ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ •
      (Pi.single i 1 + Pi.single j 1) : Point 2) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, PiLp.toLp_apply, Pi.single_apply, inv_pow, Real.sq_sqrt] at *

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
