module

public import UniqueCFT.Conformal.Transfer.TimeWindow

/-! The thermal identity on two dense families gives the commutation
of the bounded operators on the entire Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Diamond.Domain Complex Set QFTInfra.WightmanAxiom
open scoped InnerProductSpace

theorem commute_of_thermal {R : WightmanFamily 2} (B M : space R →L[ℂ] space R)
    {S T : Set (space R)} {d h c : ℝ}
    (hs : Dense S) (ht : Dense T) (hd : 0 < d) (hc : 0 < c) (hh : 2*c < h)
    (hF : ∀ x ∈ S, ∀ y ∈ T, ∃ ξ η : space R,
      x = (timeHeat R).T h ξ ∧ y = (timeHeat R).T h η ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < d} ∧
        (∀ s : ℝ, c < s → s < h-c →
          F s = ⟪(timeHeat R).T h ξ,B ((timeHeat R).T s (M ((timeHeat R).T h η)))⟫_ℂ) ∧
        (∀ s : ℝ, c < s → s < h-c → F ((-s : ℝ) : ℂ) =
          ⟪(timeHeat R).T (h-s) ξ,M ((timeHeat R).T s (B ((timeHeat R).T (h-s) η)))⟫_ℂ))
    (t : ℝ) (hh' : |t| < d) :
    Commute B ((timeGroup R Diamond.time).U t * M * (timeGroup R Diamond.time).U (-t)) := by
  let U := timeGroup R Diamond.time
  let A : space R →L[ℂ] space R := B * U.U t * M
  let D : space R →L[ℂ] space R := U.U t * M * U.U (-t) * B * U.U t
  have he (y : space R) (hy : y ∈ T) : A y = D y := by
    apply ext_inner_left ℂ
    intro x
    refine (isClosed_eq (continuous_id.inner (continuous_const (y := A y)))
      (continuous_id.inner (continuous_const (y := D y)))).closure_subset_iff.mpr ?_ (hs x)
    intro z hz
    obtain ⟨ξ,η,rfl,rfl,F,hf,hp,hn⟩ := hF z hz y hy
    exact thermal_commutator B M ξ η hd hc hh F hf hp hn t hh'
  have ha (y : space R) : A y = D y :=
    (isClosed_eq A.continuous D.continuous).closure_subset_iff.mpr he (ht y)
  apply ContinuousLinearMap.ext
  intro y
  change A (U.U (-t) y) = U.U t (M (U.U (-t) (B y)))
  rw [ha]
  change U.U t (M (U.U (-t) (B (U.U t (U.U (-t) y))))) = _
  rw [← ContinuousLinearMap.comp_apply (U.U t) (U.U (-t)), ← U.add,
    add_neg_cancel, U.zero, one_apply_eq_self]

end UniqueCFT.GNS.Spectrum.Wick
end
