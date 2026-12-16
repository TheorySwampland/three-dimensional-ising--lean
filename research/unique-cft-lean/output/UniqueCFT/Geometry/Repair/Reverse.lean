module

public import UniqueCFT.Geometry.Repair.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The orthonormal tangent frame at the second anchor. After
translation and turning, the reversed fractional coordinate has
a positive real constant term and an explicit linear coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Metric
open scoped ComplexConjugate Classical

def spin (q : ℂ) : Circle :=
  ⟨if divisor q = 0 then 1 else -divisor q / conj (divisor q),
    mem_sphere_zero_iff_norm.mpr (by
      split
      · exact norm_one
      · next h => rw [norm_div,norm_neg,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h)])⟩

def back (q w : ℂ) := (spin q : ℂ) * (w-bend q)

def backScale (q : ℂ) := ‖divisor q‖^2

def backCoeff (q : ℂ) : ℂ := ⟨-q.re/9,-(1-q.im/3)/3⟩

def backRadius (q : ℂ) (ρ : ℝ) := ρ / (backScale q + 2*ρ*(backCoeff q).im)

variable {q z : ℂ}

theorem spin_eq (hq : q.im < 3) :
    (spin q : ℂ) = -divisor q / conj (divisor q) := by
  exact ite_eq_right (divisor_ne hq)

theorem back_dist (q z w : ℂ) : dist (back q z) (back q w) = dist z w := by
  rw [back,back,dist_eq_norm,← mul_sub,sub_sub_sub_cancel_right,norm_mul,
    Circle.norm_coe,one_mul,dist_eq_norm]

theorem back_isometry (q : ℂ) : Isometry (back q) := Isometry.of_dist_eq (back_dist q)

theorem backCoeff_eq (q : ℂ) : backCoeff q = -Complex.I * conj (divisor q) / 3 := by
  have he : divisor q = ⟨1-q.im/3,q.re/3⟩ := by
    apply Complex.ext <;> simp [divisor]
    ring
  rw [he]
  apply Complex.ext <;> simp [backCoeff]
  ring

theorem back_factor (q z : ℂ) :
    (backScale q : ℂ) + backCoeff q * z = conj (divisor q) * divisor (q-z) := by
  rw [backScale,Complex.ofReal_pow,← Complex.conj_mul',backCoeff_eq]
  unfold divisor
  ring

theorem back_relates (hq : q.im < 3) (hz : (q-z).im < 3) :
    Relates (backScale q) (backCoeff q) z (back q (bend (q-z))) := by
  have h := divisor_ne hq
  have h' := divisor_ne hz
  have hc : conj (divisor q) ≠ 0 := by simpa using h
  have he : bend (q-z) - bend q = -z / (divisor (q-z) * divisor q) := by
    change (q-z)/divisor (q-z) - q/divisor q = _
    rw [div_sub_div _ _ h' h]
    congr 1
    unfold divisor
    ring
  rw [Relates,back,spin_eq hq,he,back_factor]
  field_simp

end UniqueCFT.Geometry.RepairArc
end
