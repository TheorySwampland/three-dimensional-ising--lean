module

public import UniqueCFT.Conformal.Transfer.Reality
public import UniqueCFT.Entropy.WordConjugation

/-! Pointwise conjugation on a plane record is an antiunitary
involution. This construction only needs the sub-sigma-algebra, with
no assumptions on the geometry or on the field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy Planar PulseWord.Algebra
open scoped ComplexConjugate

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {ρ : Measure α}

def conjugate (x : Space m ρ) : Space m ρ :=
  ⟨Complex.conjCLE.toContinuousLinearMap.compLp x.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (lpMeas.aestronglyMeasurable x)).congr
        (Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' x.val).symm)⟩

theorem conjugate_ae (x : Space m ρ) :
    (conjugate x).val =ᵐ[ρ] fun ω => conj (x.val ω) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp x.val

theorem conjugate_twice (x : Space m ρ) : conjugate (conjugate x) = x := by
  apply Planar.eq_of_ae
  filter_upwards [conjugate_ae (conjugate x), conjugate_ae x] with ω h₁ h₂
  rw [h₁,h₂,starRingEnd_self_apply]

theorem conjugate_smul (z : ℂ) (x : Space m ρ) :
    conjugate (z • x) = conj z • conjugate x := by
  apply Planar.eq_of_ae
  filter_upwards [conjugate_ae (z • x), conjugate_ae x,
    Lp.coeFn_smul z x.val,Lp.coeFn_smul (conj z) (conjugate x).val] with ω h₁ h₂ h₃ h₄
  refine h₁.trans (Eq.trans ?_ h₄.symm)
  change conj ((z • x.val : Lp ℂ 2 ρ) ω) = _
  rw [h₃, Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, h₂]

theorem conjugate_inner (x y : Space m ρ) :
    inner ℂ (conjugate x) (conjugate y) = inner ℂ y x := by
  change inner ℂ (conjugate x).val (conjugate y).val = inner ℂ y.val x.val
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjugate_ae x,conjugate_ae y] with ω hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

variable (m ρ) in
def recordConjugation : Conjugation (Space m ρ) where
  act := {
    toFun := conjugate
    invFun := conjugate
    left_inv := conjugate_twice
    right_inv := conjugate_twice
    map_add' := fun x y => Subtype.ext
      (Complex.conjCLE.toContinuousLinearMap.compLpL 2 ρ |>.map_add x.val y.val)
    map_smul' := conjugate_smul
    norm_map' := fun x => by
      change ‖conjugate x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) x, conjugate_inner] }
  twice := conjugate_twice
  inner_eq := conjugate_inner

end UniqueCFT.StripWindow.Interior
end
