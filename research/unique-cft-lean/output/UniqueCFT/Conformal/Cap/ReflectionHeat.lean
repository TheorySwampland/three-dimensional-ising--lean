module

public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Spectrum.Reflection

/-! Reflection intertwines real time with its inverse. The resulting
symmetric bilinear matrix element has a single bounded holomorphic
extension, hence remains symmetric on the positive imaginary axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom GNS GNS.Spectrum Diamond.Domain
open scoped InnerProductSpace

variable (R : WightmanFamily 2)

theorem reflection_time (t : ℝ) : reflection (t • Diamond.time) = -(t • Diamond.time) := by
  funext i
  fin_cases i <;> simp [reflection,Diamond.time]

theorem reflection_swap (x y : GNS.space R) :
    ⟪reflectionMap R x,y⟫_ℂ = ⟪reflectionMap R y,x⟫_ℂ := by
  simpa only [reflectionMap_twice] using reflectionMap_inner R x (reflectionMap R y)

private theorem upper_bilinear (x y : GNS.space R) :
    UpperBound (fun z => ⟪reflectionMap R x,(axis R Diamond.time time_future).act z y⟫_ℂ)
      (‖x‖*‖y‖) where
  hol := (innerSL ℂ _).differentiable.comp_differentiableOn
    ((axis R Diamond.time time_future).upper y).hol
  cont := (innerSL ℂ _).continuous.comp_continuousOn
    ((axis R Diamond.time time_future).upper y).cont
  bound z hz := (norm_inner_le_norm _ _).trans (mul_le_mul
    ((reflectionMap R).norm_map _).le (((axis R Diamond.time time_future).upper y).bound z hz)
      (norm_nonneg _) (norm_nonneg _))

theorem reflection_axis {z : ℂ} (hz : 0 ≤ z.im) (x y : GNS.space R) :
    ⟪reflectionMap R x,(axis R Diamond.time time_future).act z y⟫_ℂ =
      ⟪reflectionMap R y,(axis R Diamond.time time_future).act z x⟫_ℂ := by
  refine (upper_bilinear R x y).unique (upper_bilinear R y x) (fun t => ?_) hz
  rw [axis_real,reflection_swap,reflectionMap_translation,reflection_time]
  have he := (translationUnitary R (t • Diamond.time)).inner_map_map
    (translation R (-(t • Diamond.time)) (reflectionMap R y)) x
  rw [translationUnitary_apply,translationUnitary_apply,← ContinuousLinearMap.comp_apply,
    ← translation_add,add_neg_cancel,translation_zero,one_apply_eq_self] at he
  exact he.symm

theorem reflection_heat {τ : ℝ} (hτ : 0 ≤ τ) (x : GNS.space R) :
    (wedgeConjugation R).act ((timeHeat R).T τ x) =
      (timeHeat R).T τ ((wedgeConjugation R).act x) := by
  let U := positiveSpectrum R Diamond.time time_future
  apply ext_inner_right ℂ
  intro y
  change ⟪reflectionMap R ((timeHeat R).T τ x),y⟫_ℂ =
    ⟪continuation U (vertical τ) (reflectionMap R x),y⟫_ℂ
  rw [reflection_swap,← ContinuousLinearMap.adjoint_inner_right,vertical_selfAdjoint U hτ]
  exact reflection_axis R (z := vertical τ) (by simpa using hτ) y x

end UniqueCFT.Cap
end
