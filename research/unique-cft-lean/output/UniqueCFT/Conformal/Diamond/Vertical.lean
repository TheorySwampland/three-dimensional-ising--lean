module

public import UniqueCFT.Conformal.Diamond.Reading
import Mathlib.Tactic.Module

/-! Recover all vertical values from a single vector Q and the ordinary
generators. Only vertical diamonds are read from the resulting function.
No closedness of a difference of unbounded operators is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Right side of the translation formula, read on a vertical diamond. -/
def vertical (P : Point 2 →ₗ[ℝ] E) (D : E) (B : Fin 2 → E) (Q : E)
    (z a : Point 2) : E :=
  let R := a 0 / 2
  let x := -(z + R • time)
  (R/2) • P time - R⁻¹ • (Q + x 0 • D + P (realTimeVector x) + x 1 • B 0 + x 2 • B 1)

theorem centered_vertical (P : Point 2 →ₗ[ℝ] E) (D : E) (B : Fin 2 → E) (Q : E)
    (R : ℝ) (x : Point 2) :
    centered (vertical P D B Q) R (-x) =
      (R/2) • P time - R⁻¹ • (Q + x 0 • D + P (realTimeVector x) + x 1 • B 0 + x 2 • B 1) := by
  simp only [centered, vertical, Pi.smul_apply, smul_eq_mul, time_zero, mul_one,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel, neg_neg]

theorem generator_vertical (P : Point 2 →ₗ[ℝ] E) (D : E) (B : Fin 2 → E) (Q : E)
    (x : Point 2) {R : ℝ} (hr : 0 < R) :
    generator (vertical P D B Q) P R (-x) =
      Q + x 0 • D + P (realTimeVector x) + x 1 • B 0 + x 2 • B 1 := by
  rw [generator, centered_vertical, smul_sub, smul_inv_smul₀ hr.ne']
  module

theorem vertical_pullback (P : Point 2 →ₗ[ℝ] E) (D : E) (B : Fin 2 → E) (Q : E) (L : ℝ) :
    (Reading.mk (vertical P D B Q) D P B).Pullback L := by
  have h₀ : realTimeVector 0 = 0 := by simp [realTimeVector, minkowski]
  intro x R S hr _ hs _
  have he := generator_vertical P D B Q 0 hs
  simp only [neg_zero, Pi.zero_apply, zero_smul, h₀, map_zero, add_zero] at he
  exact (generator_vertical P D B Q x hr).trans (by rw [Reading.origin]; simp only [he])

end UniqueCFT.Diamond
end
