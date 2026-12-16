module

public import UniqueCFT.Conformal.Pressure.Axis
public import UniqueCFT.Conformal.Spectrum.Unique
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The imaginary-time semigroup of a translation axis

Only the contractive continuation and its unitary real boundary are
used. The heat family need not have an explicitly given generator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Complex Diamond.Domain Geometry.Wedge
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : TubeAxis H} {U : Flow (Motion H)}

def heat (A : TubeAxis H) (u : ℝ) := A.act (vertical u)

theorem heat_contract {u : ℝ} (hu : 0 ≤ u) (x : H) : ‖heat A u x‖ ≤ ‖x‖ :=
  A.contract (by simpa using hu : 0 ≤ (vertical u).im) x

theorem heat_product (h : ∀ t : ℝ, ∀ x, C.act t x = A.act t (B.act t x))
    {u : ℝ} (hu : 0 ≤ u) (x : H) : heat C u x = heat A u (heat B u x) :=
  (C.upper x).unique (A.product (B.upper x)) (fun t => h t x)
    (by simpa using hu : 0 ≤ (vertical u).im)

private theorem reflect_scalar {F : ℂ → ℂ} {r : ℝ} (h : UpperBound F r) :
    UpperBound (fun z => conj (F (-conj z))) r := by
  constructor
  · intro z hz
    have hn : 0 < (-conj z).im := by simpa using! hz
    have hd := h.hol.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hn)
    have hd' : DifferentiableAt ℂ (fun w => F (-w)) (conj z) :=
      hd.comp (conj z) differentiableAt_id.neg
    simpa only [Function.comp_def, conj_conj] using hd'.conj_conj.differentiableWithinAt
      (s := {w : ℂ | 0 < w.im})
  · exact continuous_star.comp_continuousOn
      (h.cont.comp (continuous_star.neg.continuousOn)
        (fun _ hz => by simpa only [Set.mem_ofPred_eq, neg_im, star_def, conj_im, neg_neg] using hz))
  · intro z hz
    rw [norm_conj]
    exact h.bound _ (by simpa using hz)

private theorem coefficient (A : TubeAxis H) (x y : H) :
    UpperBound (fun z => ⟪x, A.act z y⟫_ℂ) (‖x‖ * ‖y‖) where
  hol := (innerSL ℂ x).differentiable.comp_differentiableOn (A.upper y).hol
  cont := (innerSL ℂ x).continuous.comp_continuousOn (A.upper y).cont
  bound _ hz := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.contract hz y) (norm_nonneg _))

variable (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem heat_inner {u : ℝ} (hu : 0 ≤ u) (x y : H) :
    ⟪x, heat A u y⟫_ℂ = ⟪heat A u x, y⟫_ℂ := by
  have he (t : ℝ) : ⟪x, A.act t y⟫_ℂ = conj ⟪y, A.act (-conj (t : ℂ)) x⟫_ℂ := by
    rw [conj_ofReal, ← ofReal_neg, h, h, inner_conj_symm, U.neg]
    change ⟪x,U t y⟫_ℂ = ⟪(U t).symm x,y⟫_ℂ
    rw [← (U t).inner_map_map ((U t).symm x), (U t).apply_symm_apply]
  have hz := (coefficient A x y).unique (reflect_scalar (coefficient A y x)) he
    (by simpa using hu : 0 ≤ (vertical u).im)
  rw [inner_conj_symm, show -conj (vertical u) = vertical u by simp [vertical]] at hz
  exact hz

theorem heat_zero (x : H) : heat A 0 x = x := by
  rw [heat, show vertical 0 = ((0 : ℝ) : ℂ) by simp [vertical], h, U.zero]
  rfl

private theorem axis_real_add {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : H) :
    A.act (z+t) x = A.act z (U t x) := by
  refine ((A.upper x).shift (show 0 ≤ (t : ℂ).im by simp)).unique
    (A.upper (U t x)) (fun s => ?_) hz
  rw [← ofReal_add, h, h, U.add]
  rfl

theorem heat_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x : H) :
    heat A (u+v) x = heat A u (heat A v x) := by
  have hw : 0 ≤ (vertical v).im := by simpa using hv
  have hc (t : ℝ) : A.act (vertical v) (U t x) = U t (A.act (vertical v) x) := by
    refine (A.upper (U t x)).unique
      ((A.upper x).map (U t).toContinuousLinearEquiv.toContinuousLinearMap
        (fun y => (U t).norm_map y |>.le)) (fun s => ?_) hw
    change A.act s (U t x) = U t (A.act s x)
    rw [h, h]
    exact DFunLike.congr_fun (U.commute s t).eq x
  rw [heat, show vertical (u+v) = vertical u + vertical v by simp [vertical, add_mul]]
  refine ((A.upper x).shift hw).unique (A.upper (heat A v x)) (fun t => ?_)
    (by simpa using hu : 0 ≤ (vertical u).im)
  rw [add_comm, axis_real_add h hw, hc, h]
  rfl

end UniqueCFT.Entropy.Pressure
end
