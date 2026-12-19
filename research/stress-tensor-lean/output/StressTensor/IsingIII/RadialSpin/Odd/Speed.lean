module

public import StressTensor.IsingIII.RadialSpin.Odd.Casimir
public import StressTensor.Unitarity.Finite.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! At maximal angular speed the commutators force the raising pair to
vanish. This identifies the Casimir eigenvalue on the extremal plane. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open StressTensor.Unitarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem raising_zero (X : E →ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (hmax : ∀ y, ‖X y‖ ≤ s * ‖y‖) (a b : E)
    (ha : X a = (s+1) • b) (hb : X b = -((s+1) • a)) :
    a = 0 ∧ b = 0 := by
  have hp : 0 ≤ s + 1 := add_nonneg hs.le zero_le_one
  have h₁ := hmax a
  have h₂ := hmax b
  rw [ha, norm_smul, Real.norm_of_nonneg hp] at h₁
  rw [hb, norm_neg, norm_smul, Real.norm_of_nonneg hp] at h₂
  constructor <;> apply norm_eq_zero.mp <;>
    linarith only [h₁, h₂, norm_nonneg a, norm_nonneg b]

/-- A vector on which the skew generator squares to its extremal
eigenvalue has the corresponding spin Casimir. -/
theorem casimir_at_max (A : Angular E) {s : ℝ} (hs : 0 < s) (v : E)
    (hmax : ∀ y, ‖A.X y‖ ≤ s * ‖y‖) (hxx : A.X (A.X v) = -(s^2) • v) :
    A.C v = (s*(s+1)) • v := by
  let w := s⁻¹ • A.X v
  have hv : A.X v = s • w := (smul_inv_smul₀ hs.ne' _).symm
  have hw : A.X w = (-s) • v := by
    unfold w
    rw [map_smul, hxx, smul_smul, mul_neg, pow_two, inv_mul_cancel_left₀ hs.ne']
  have xz (y : E) : A.X (A.Z y) = A.Z (A.X y) - A.Y y := by
    rw [sub_eq_iff_eq_add'.mp (A.ZX y), add_sub_cancel_right]
  have ha : A.X (A.Y v - A.Z w) = (s+1) • (A.Y w + A.Z v) := by
    rw [map_sub, sub_eq_iff_eq_add.mp (A.XY v), xz, hv, hw,
      map_smul A.Y s w, map_smul A.Z (-s) v]
    module
  have hb : A.X (A.Y w + A.Z v) = -((s+1) • (A.Y v - A.Z w)) := by
    rw [map_add, sub_eq_iff_eq_add.mp (A.XY w), xz, hv, hw,
      map_smul A.Y (-s) v, map_smul A.Z s w]
    module
  obtain ⟨h₁, h₂⟩ := raising_zero A.X hs hmax _ _ ha hb
  have hyz := A.YZ w
  rw [← sub_eq_zero.mp h₁, eq_neg_of_add_eq_zero_left h₂, map_neg, hw] at hyz
  rw [Angular.C, hxx, sub_eq_iff_eq_add.mp hyz]
  module

/-- Below energy m + 1 every angular velocity is strictly less than m
for any real threshold m at least one. -/
theorem strict_speed [FiniteDimensional ℝ E] (A : Angular E) {d m : ℝ}
    (hp : A.Positive d) (hm : 1 ≤ m) (hd : d < m + 1) (u : E) (hu : u ≠ 0) :
    ‖A.X u‖ < m * ‖u‖ := by
  have : Nontrivial E := nontrivial_of_ne u 0 hu
  obtain ⟨v, hv, hmax, hxx⟩ := exists_skew_max A.X A.skewX
  by_contra! h
  have hms : m ≤ ‖A.X v‖ :=
    le_of_mul_le_mul_right (h.trans (hmax u)) (norm_pos_iff.mpr hu)
  have hs := hm.trans hms
  have hv' : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ one_pos)
  have hc := casimir_at_max A (zero_lt_one.trans_le hs) v hmax hxx
  exact hd.not_ge ((add_le_add_left hms 1).trans (energy_of_casimir A hp hs hv' hc))

end StressTensor.IsingIII.RadialSpin.Odd
