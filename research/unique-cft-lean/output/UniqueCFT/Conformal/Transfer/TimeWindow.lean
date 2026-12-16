module

public import UniqueCFT.Conformal.Transfer.TimeAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two Euclidean orderings imply the real-time commutator identity

Equality on the positive and negative real intervals propagates to
opposite vertical edges of a common holomorphic function.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Diamond.Domain Complex TimeWindow QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {R : WightmanFamily 2} (B M : space R →L[ℂ] space R)
    (ξ η : space R) {d h c : ℝ}

private theorem positive_value (t : ℝ) :
    positiveOrder (axis R Diamond.time time_future) B M ξ η (vertical (-t)) =
      ⟪ξ,B ((timeGroup R Diamond.time).U t (M η))⟫_ℂ := by
  have he : vertical (-t) * I = (t : ℂ) := by
    rw [vertical, mul_assoc, I_mul_I, ofReal_neg]
    ring
  rw [positiveOrder, he]
  exact congrArg (fun x => ⟪ξ,B x⟫_ℂ)
    (continuation_real (positiveSpectrum R Diamond.time time_future) t (M η))

private theorem negative_real {s : ℝ} (hs : s < h) :
    negativeOrder (axis R Diamond.time time_future) B M ξ η h s =
      ⟪(timeHeat R).T (h-s) ξ,M ((timeHeat R).T s (B ((timeHeat R).T (h-s) η)))⟫_ℂ := by
  rw [negativeOrder, ← ofReal_sub]
  exact (heat_inner (positiveSpectrum R Diamond.time time_future)
    (sub_nonneg.mpr hs.le) ξ (M ((timeHeat R).T s (B ((timeHeat R).T (h-s) η))))).symm

private theorem negative_value (hh : 0 < h) (t : ℝ) :
    negativeOrder (axis R Diamond.time time_future) B M ξ η h (vertical t) =
      ⟪(timeHeat R).T h ξ,(timeGroup R Diamond.time).U t
        (M ((timeGroup R Diamond.time).U (-t)
          (B ((timeGroup R Diamond.time).U t ((timeHeat R).T h η)))))⟫_ℂ := by
  let p := positiveSpectrum R Diamond.time time_future
  let A := axis R Diamond.time time_future
  let U := timeGroup R Diamond.time
  have h₁ : vertical t * I = ((-t : ℝ) : ℂ) := by
    rw [vertical, mul_assoc, I_mul_I, ofReal_neg]
    ring
  have h₂ : ((h : ℂ) - vertical t) * I = vertical h + (t : ℂ) := by
    rw [sub_mul, h₁, ofReal_neg, sub_neg_eq_add]
    rfl
  have hzero : 0 ≤ (vertical h).im := by simpa using hh.le
  have he (x : space R) : A.act (vertical h + (t : ℂ)) x = (timeHeat R).T h (U.U t x) :=
    continuation_add_real p hzero t x
  have he' (x : space R) : A.act (vertical h + (t : ℂ)) x = U.U t ((timeHeat R).T h x) :=
    (continuation_add_real p hzero t x).trans (continuation_commute p hzero t x)
  have hn (x : space R) : A.act ((-t : ℝ) : ℂ) x = U.U (-t) x :=
    continuation_real p (-t) x
  rw [negativeOrder, h₁, h₂, he, hn, he']
  exact (heat_inner p hh.le ξ
    (U.U t (M (U.U (-t) (B (U.U t ((timeHeat R).T h η))))))).symm

theorem thermal_commutator (hd : 0 < d) (hc : 0 < c) (hh : 2*c < h)
    (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < d})
    (hp : ∀ s : ℝ, c < s → s < h-c →
      F s = ⟪(timeHeat R).T h ξ,B ((timeHeat R).T s (M ((timeHeat R).T h η)))⟫_ℂ)
    (hn : ∀ s : ℝ, c < s → s < h-c →
      F ((-s : ℝ) : ℂ) = ⟪(timeHeat R).T (h-s) ξ,
        M ((timeHeat R).T s (B ((timeHeat R).T (h-s) η)))⟫_ℂ)
    (t : ℝ) (ht : |t| < d) :
    ⟪(timeHeat R).T h ξ,B ((timeGroup R Diamond.time).U t (M ((timeHeat R).T h η)))⟫_ℂ =
      ⟪(timeHeat R).T h ξ,(timeGroup R Diamond.time).U t
        (M ((timeGroup R Diamond.time).U (-t)
          (B ((timeGroup R Diamond.time).U t ((timeHeat R).T h η)))))⟫_ℂ := by
  let A := axis R Diamond.time time_future
  have hr := positiveOrder_regular (d := d) (h := h) A B M
    ((timeHeat R).T h ξ) ((timeHeat R).T h η)
  have he := edge_unique hd hc hh hf hr.hol hr.cont hp (-t) (by rwa [abs_neg])
  have hneg : DifferentiableOn ℂ (fun z => F (-z)) {z : ℂ | |z.im| < d} :=
    hf.comp (differentiable_neg.differentiableOn) (fun z hz => by
      change |(-z).im| < d
      simpa using hz)
  have hs := negativeOrder_regular (d := d) (h := h) A B M ξ η
  have hv := edge_unique hd hc hh hneg hs.hol hs.cont (fun s h₁ h₂ => by
    rw [← ofReal_neg, hn s h₁ h₂]
    exact (negative_real B M ξ η (by linarith : s < h)).symm) t ht
  rw [positive_value] at he
  rw [negative_value B M ξ η (by linarith)] at hv
  have hv' : vertical (-t) = -vertical t := by simp [vertical]
  rw [hv'] at he
  exact he.symm.trans hv

end UniqueCFT.GNS.Spectrum.Wick
end
