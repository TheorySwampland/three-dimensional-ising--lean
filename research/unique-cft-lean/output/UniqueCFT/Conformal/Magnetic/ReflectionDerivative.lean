module

public import UniqueCFT.Conformal.Magnetic.LocalReflection
public import UniqueCFT.Conformal.Magnetic.TimeDomain
import Mathlib.Tactic.Abel

/-! Time reflection fixes a real even average, interchanges the two
skew generators with a minus sign, and hence fixes their difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Entropy.PulseWord.Algebra UniqueCFT.Modular.Inclusion
open Diamond.Domain Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : Conjugation E) {Ω x : E} {P Q : ℝ → VonNeumannAlgebra E}
    {v : ℝ → E} {g : ℝ → ℝ} {h : ℝ}

theorem reflection_window {U : OneParameterUnitaryGroup E} {f : ℝ → ℝ}
    (hu : ∀ t y, J.act (U.U t y) = U.U (-t) (J.act y))
    (hf : Continuous f) (hc : HasCompactSupport f) (he : Function.Even f)
    (hx : J.act x = x) (h : ℝ) : J.act (window U f h x) = window U f h x := by
  change reflectionReal J (window U f h x) = _
  rw [window, ← (reflectionReal J).integral_comp_comm (integrable_window U hf hc h x)]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [map_smul, reflectionReal_apply, hu, hx, he s, mul_neg]

theorem reflection_tangent (hp : StandardAt (P h) Ω) (hq : StandardAt (Q h) Ω)
    (hΩ : J.act Ω = Ω) (hm : J.image (P h) = Q h) (hx : J.act (v h) = v h)
    (hd : DifferentiableAt ℝ (fun t => localFlow Ω P h t (v h)) 0)
    (hd' : DifferentiableAt ℝ (fun t => localFlow Ω Q h t (v h)) 0) :
    J.act (tangent (localFlow Ω P) v h) = -tangent (localFlow Ω Q) v h := by
  have hf := (reflectionReal J).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  change HasDerivAt (fun t => J.act (localFlow Ω P h t (v h)))
    (J.act (tangent (localFlow Ω P) v h)) 0 at hf
  simp_rw [localFlow_reflect J hp hq hΩ hm, hx] at hf
  apply hf.unique
  have hh : HasDerivAt (fun t => localFlow Ω Q h t (v h))
      (tangent (localFlow Ω Q) v h) (-(0 : ℝ)) := by
    rw [neg_zero]
    exact hd'.hasDerivAt
  simpa only [Function.comp_def, neg_smul, one_smul] using
    hh.scomp (0 : ℝ) (HasDerivAt.neg (hasDerivAt_id' (0 : ℝ)))

theorem reflection_difference
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (P h) Ω)
    (hq : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (Q h) Ω) (hΩ : J.act Ω = Ω)
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0, J.image (P h) = Q h)
    (hx : ∀ᶠ h : ℝ in 𝓝[>] 0, J.act (v h) = v h)
    (hu : SmoothOrbit (localFlow Ω P) v g) (hv : SmoothOrbit (localFlow Ω Q) v g) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, J.act (tangent (localFlow Ω P) v h - tangent (localFlow Ω Q) v h) =
      tangent (localFlow Ω P) v h - tangent (localFlow Ω Q) v h := by
  filter_upwards [hp, hq, hm, hx, hu.smooth, hv.smooth] with h hP hQ hM hX hU hV
  have he := reflection_tangent J hP hQ hΩ hM hX
    (hU.differentiable (by simp) 0) (hV.differentiable (by simp) 0)
  have he' := congrArg J.act he
  rw [J.twice, map_neg] at he'
  rw [map_sub, he, ← neg_eq_iff_eq_neg.mpr he']
  abel

end UniqueCFT.Magnetic
end
