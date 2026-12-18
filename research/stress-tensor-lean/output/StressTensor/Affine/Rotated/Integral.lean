module

public import StressTensor.Affine.Rotated.Basic
import Mathlib.Algebra.Ring.Int.Parity

/-! Commensurable orientations. If sU has integer entries, every
tile center at lattice scale s is an actual site. The odd squares
condition supplies such scales for a dense set of reflections. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix UniqueCFT.Radial

def IntegralAt (s : ℕ) (U : Tensor) : Prop :=
  ∀ i j, ∃ z : ℤ, (s:ℝ) * U i j = z

variable {s q : ℕ} {U : Tensor}

theorem IntegralAt.mul (h : IntegralAt q U) (n : ℕ) : IntegralAt (q*n) U := by
  intro i j
  obtain ⟨z,hz⟩ := h i j
  refine ⟨n*z, ?_⟩
  push_cast
  rw [mul_right_comm, hz, mul_comm]

theorem IntegralAt.of_dvd (h : IntegralAt q U) (hd : q ∣ s) : IntegralAt s U := by
  obtain ⟨n,rfl⟩ := hd
  exact h.mul n

theorem IntegralAt.transpose (h : IntegralAt q U) : IntegralAt q U.transpose :=
  fun i j => h j i

theorem integral_one (s : ℕ) : IntegralAt s 1 := by
  intro i j
  by_cases he : i = j
  · subst j; exact ⟨s, by rw [Matrix.one_apply_eq, mul_one, Int.cast_natCast]⟩
  exact ⟨0, by simp [he]⟩

theorem odd_householder (z : Site) (hz : Odd (∑ d, (z d)^2)) :
    ∃ q : ℕ, Odd q ∧ IntegralAt q (householder (latticePoint 1 z)) := by
  let q := (∑ d, (z d)^2).natAbs
  have hq : Odd q := hz.natAbs
  have hp : (q:ℝ) ≠ 0 := (show 0 < (q:ℝ) by exact_mod_cast hq.pos).ne'
  have hl : UniqueCFT.sqLength (latticePoint 1 z) = (q:ℝ) := by
    unfold q
    rw [Nat.cast_natAbs, abs_of_nonneg (by positivity)]
    simp [UniqueCFT.sqLength, dotProduct, latticePoint, sq]
  refine ⟨q,hq,fun i j => ?_⟩
  obtain ⟨a,ha⟩ := integral_one q i j
  refine ⟨a - 2*z i*z j, ?_⟩
  rw [householder, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, hl, mul_sub, ha]
  simp only [latticePoint,one_mul]
  push_cast
  field_simp

end StressTensor.Affine.Rotated
end
