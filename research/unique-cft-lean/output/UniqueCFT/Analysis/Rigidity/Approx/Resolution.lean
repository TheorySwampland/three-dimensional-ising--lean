module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! A triangular system in finitely many coordinates. Its equations
have nonzero diagonal derivatives at the given formal solution.
Recover the original coordinates by convergent substitution, retaining
a single nonvanishing condition to clear the denominators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ ι δ : Type} {n : ℕ}

structure Triangular (g : Fin n → MvPowerSeries δ ℂ) (j : Fin n ↪ δ)
    (w : δ → MvPowerSeries τ ℂ) : Prop where
  centered : ∀ i, constantCoeff (w i) = 0
  conv : ∀ i, Conv (g i)
  root : ∀ i, subst w (g i) = 0
  diag : ∀ i, subst w (pderiv (j i) (g i)) ≠ 0
  upper : ∀ i l, i < l → pderiv (j l) (g i) = 0

structure Resolution (F : ι → MvPowerSeries σ ℂ) (Z : σ → MvPowerSeries τ ℂ) where
  vars : Type
  [finite : Finite vars]
  n : ℕ
  g : Fin n → MvPowerSeries vars ℂ
  j : Fin n ↪ vars
  W : vars → MvPowerSeries τ ℂ
  triangle : Triangular g j W
  A : σ → MvPowerSeries vars ℂ
  conv : ∀ i, Conv (A i)
  centered : ∀ i, constantCoeff (A i) = 0
  lift : ∀ i, subst W (A i) = Z i
  s : MvPowerSeries vars ℂ
  conv_s : Conv s
  ne : subst W s ≠ 0
  sound : ∀ w : vars → MvPowerSeries τ ℂ, (∀ i, constantCoeff (w i) = 0) →
    subst w s ≠ 0 → (∀ i, subst w (g i) = 0) →
    ∀ i, subst (fun k => subst w (A k)) (F i) = 0

attribute [instance] Resolution.finite

end UniqueCFT.Rigidity.Approx
end
