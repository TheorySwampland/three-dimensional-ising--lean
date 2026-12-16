module

public import UniqueCFT.Entropy.Planar.Matrix.Bounded
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Bisection of a self-adjoint element by its nonpositive spectral projection.
Only the continuous functional calculus and a kernel projection are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Partition

open scoped CStarAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Z : VonNeumannAlgebra H} {a : Op H}

/-- Project onto the kernel of the positive part. -/
def cut (a : Op H) : Op H := (a⁺).ker.starProjection

theorem cut_proj (a : Op H) : IsStarProjection (cut a) := isStarProjection_starProjection

theorem cut_mem (ha : a ∈ Z) : cut a ∈ Z := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (cut_proj a) Z).mpr
  intro y hy
  rw [cut, Submodule.range_starProjection, Module.End.mem_invtSubmodule]
  intro v hv
  change a⁺ v = 0 at hv
  change a⁺ (y v) = 0
  have hc : Commute a y := VonNeumannAlgebra.mem_commutant_iff.mp hy _ ha
  have hh : Commute a⁺ y := hc.cfcₙ_real (·⁺)
  rw [show a⁺ (y v) = y (a⁺ v) from DFunLike.congr_fun hh.eq v, hv, map_zero]

theorem cut_posPart (a : Op H) : cut a * a⁺ = 0 := by
  have hz : a⁺ * cut a = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (a⁺).ker.starProjection_apply_mem v
  have hp : IsSelfAdjoint a⁺ := by
    rw [CFC.posPart_def]
    exact .cfcₙ
  apply star_injective
  rw [star_mul, hp.star_eq, (cut_proj a).isSelfAdjoint.star_eq, hz, star_zero]

theorem cut_negPart (a : Op H) : cut a * a⁻ = a⁻ := by
  apply ContinuousLinearMap.ext
  intro v
  apply Submodule.starProjection_eq_self_iff.mpr
  exact DFunLike.congr_fun (CFC.posPart_mul_negPart a) v

/-- The sign is chosen to be negative on the zero eigenspace. -/
def sign (a : Op H) : Op H := 1 - (cut a + cut a)

theorem sign_mem (ha : a ∈ Z) : sign a ∈ Z :=
  sub_mem (one_mem _) (add_mem (cut_mem ha) (cut_mem ha))

theorem sign_self (a : Op H) : IsSelfAdjoint (sign a) := by
  unfold IsSelfAdjoint sign
  rw [star_sub, star_one, star_add, (cut_proj a).isSelfAdjoint.star_eq]

theorem sign_sq (a : Op H) : sign a * sign a = 1 := by
  have hp : cut a * cut a = cut a := (cut_proj a).isIdempotentElem
  unfold sign
  simp only [mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one, hp]
  abel

theorem sign_norm (a : Op H) : ‖sign a‖ ≤ 1 := by
  apply norm_of_partial
  rw [(sign_self a).star_eq, sign_sq, one_mul]

private theorem sign_mul (ha : IsSelfAdjoint a) :
    sign a * a = cfc (fun x : ℝ => ‖x‖) a := by
  rw [← CFC.abs_eq_cfc_norm a ha, ← CFC.posPart_add_negPart a ha]
  conv_lhs => rhs; rw [← CFC.posPart_sub_negPart a ha]
  simp only [sign, sub_mul, one_mul, add_mul, mul_sub, cut_posPart, cut_negPart]
  abel

theorem bisect (ha : IsSelfAdjoint a) : ‖a - (‖a‖ / 2) • sign a‖ ≤ ‖a‖ / 2 := by
  let r := ‖a‖ / 2
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (by norm_num)
  have hb : ‖sign a * a - r • (1 : Op H)‖ ≤ r := by
    rw [sign_mul ha, ← Algebra.algebraMap_eq_smul_one, ← cfc_const r a ha,
      ← cfc_sub _ _]
    apply norm_cfc_le hr
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    unfold r
    constructor <;> linarith [norm_nonneg x, spectrum.norm_le_norm_of_mem hx]
  have he : a - r • sign a = sign a * (sign a * a - r • (1 : Op H)) := by
    rw [mul_sub, ← mul_assoc, sign_sq, one_mul, mul_smul_comm, mul_one]
  change ‖a - r • sign a‖ ≤ r
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (sign_norm _)).trans hb)

end UniqueCFT.Entropy.Planar.Partition
end
