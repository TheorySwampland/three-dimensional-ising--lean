module

public import UniqueCFT.Entropy.WordOptimal
import Mathlib.Tactic.Linarith

/-!
# The resolvent defect from two stationary trial equations

The joint vector and the reference vector use the same product
decomposition of a trial. Enlarging the first algebra leaves both
unchanged. The square of the reference difference can be discarded.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

namespace Trial

def Stationary (u : Trial A B) (Ω : H) (t : ℝ) : Prop :=
  ∀ v : Trial A B, (inner ℂ Ω (v.joint Ω)).re =
    t * (inner ℂ (u.joint Ω) (v.joint Ω)).re +
      (inner ℂ (v.reference Ω) (u.reference Ω)).re

theorem Stationary.value {u : Trial A B} (hu : u.Stationary Ω t) :
    (inner ℂ Ω (u.joint Ω)).re =
      t * ‖u.joint Ω‖ ^ 2 + ‖u.reference Ω‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u.joint Ω),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)]
  exact hu u

theorem Stationary.gap {u : Trial A B} {v : Trial P B} (hu : u.Stationary Ω t)
    (hv : v.Stationary Ω t) (hp : P ≤ A) :
    t * ‖u.joint Ω - v.joint Ω‖^2 ≤
      (inner ℂ Ω (u.joint Ω)).re - (inner ℂ Ω (v.joint Ω)).re := by
  have hh : (inner ℂ Ω (v.joint Ω)).re =
      t * (inner ℂ (u.joint Ω) (v.joint Ω)).re +
        (inner ℂ (v.reference Ω) (u.reference Ω)).re := hu (v.enlarge hp le_rfl)
  have h₁ := sq_nonneg ‖v.reference Ω - u.reference Ω‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h₁ ⊢
  change 0 ≤ ‖v.reference Ω‖^2 - 2 * (inner ℂ (v.reference Ω) (u.reference Ω)).re +
    ‖u.reference Ω‖^2 at h₁
  change t * (‖u.joint Ω‖^2 - 2 * (inner ℂ (u.joint Ω) (v.joint Ω)).re +
    ‖v.joint Ω‖^2) ≤ _
  linarith only [hu.value, hv.value, hh, h₁]

end Trial

/-- The spectral stationary equation on the product algebra, evaluated
on an arbitrary product trial. -/
def StationaryOperator (A B : VonNeumannAlgebra H) (Ω : H) (t : ℝ) (x : H →L[ℂ] H) : Prop :=
  ∃ u : Trial A B, u.operator = x ∧ u.Stationary Ω t

theorem StationaryOperator.gap {x y : H →L[ℂ] H} (hx : StationaryOperator A B Ω t x)
    (hy : StationaryOperator P B Ω t y) (hp : P ≤ A) (ht : 0 < t) :
    ‖t • (x Ω) - t • (y Ω)‖^2 ≤ t * (expect Ω x).re - t * (expect Ω y).re := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, expect_apply, expect_apply,
    Trial.operator_apply, Trial.operator_apply, mul_pow, sq t, mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hu.gap hv hp) ht.le

namespace Spectrum

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {R : Spectrum A ι} {S : Spectrum B κ} {T : Spectrum (join A B) τ}

theorem stationary_operator (ha : Factor A) (hab : Apart A B) (hr : R.Diagonal Ω)
    (hs : S.Diagonal Ω) (hT : T.Diagonal Ω) (ht : 0 < t) :
    StationaryOperator A B Ω t
      (star (T.optimum (R.product S ha hab) (R.independent S Ω) Ω t)) := by
  let W := R.product S ha hab
  let w := R.independent S Ω
  have hw (j) : 0 ≤ w j :=
    mul_nonneg ((R.ray j.1).weight_nonneg Ω) ((S.ray j.2).weight_nonneg Ω)
  obtain ⟨u, hu⟩ := Trial.exists_operator ha hab (star_mem (T.optimum_mem W w Ω t))
  refine ⟨u, hu, fun v => ?_⟩
  have hm : ∀ a ∈ A, ∀ b ∈ B, W.mix w (a*b) = expect Ω a * expect Ω b :=
    fun _ h₁ _ h₂ => R.product_mix S ha hab hr hs h₁ h₂
  have he := congrArg Complex.re (T.equation W w hT hw ht _ v.operator_mem)
  rw [show T.optimum W w Ω t = star u.operator by rw [hu, star_star],
    expect_star_mul, Trial.product_value _ _ hab hm, expect_apply, Complex.add_re,
    Complex.re_ofReal_mul, Trial.operator_apply, Trial.operator_apply] at he
  exact he

end Spectrum
end UniqueCFT.Entropy.PulseWord.Algebra
end
