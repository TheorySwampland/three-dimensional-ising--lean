module

public import UniqueCFT.Analysis.Rigidity.Approx.WithParameters
public import UniqueCFT.Analysis.Rigidity.Approx.Inverse
public import UniqueCFT.Analysis.Rigidity.Approx.Contact
public import UniqueCFT.Analysis.Rigidity.Arc.Approximation

/-! Approximation with fixed source coordinates. An approximation
through degree one has an invertible source part. Substituting its
convergent inverse fixes the parameters exactly and leaves all of
the original constants unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries WithParameters

variable {τ I J : Type} [Finite τ] [Finite I] [Finite J]

theorem Approximation.fixed (h : Approximation τ)
    (F : J → MvPowerSeries (τ ⊕ I) ℂ) (Z : τ ⊕ I → MvPowerSeries τ ℂ)
    (hc : ∀ j, Conv (F j)) (hz : ∀ i, constantCoeff (Z i) = 0)
    (he : ∀ j, subst Z (F j) = 0) (ht : ∀ t, Z (.inl t) = X t) :
    ∃ w : τ ⊕ I → MvPowerSeries τ ℂ, (∀ i, Conv (w i)) ∧
      (∀ i, constantCoeff (w i) = 0) ∧ (∀ j, subst w (F j) = 0) ∧
      ∀ t, w (.inl t) = X t := by
  obtain ⟨w,hw,hz',he',hs⟩ := h F Z hc hz he 2
  obtain ⟨U,hU,hu,hx⟩ := inverse_of_jet (T := fun t => w (.inl t))
    (fun t => hw (.inl t)) (fun t d hd => (hs (.inl t) d hd).trans (by rw [ht]))
  have hsU := hasSubst_of_constantCoeff_zero hu
  have hsw := hasSubst_of_constantCoeff_zero hz'
  refine ⟨fun i => subst U (w i),fun i => (hw i).subst hU hu,
    fun i => constantCoeff_subst_eq_zero hsU hu (hz' i),?_,hx⟩
  intro j
  rw [← subst_comp_subst_apply hsw hsU,he',← substAlgHom_apply hsU,map_zero]

theorem Approximation.preserves (h : Approximation τ) :
    Arc.PreservesConstants (convergent τ).val.toRingHom := by
  intro I J hI hJ P x hx
  let a (i : I) := constantCoeff (x i)
  let F (j : J) := augment a (P j)
  obtain ⟨w,hw,hz,he,ht⟩ := h.fixed F (centered x) (fun j => conv a (P j))
    (centered_zero x) (fun j => (centered_eval x (P j)).trans (hx j)) (fun _ => rfl)
  let y : I → convergent τ := fun i =>
    ⟨w (.inr i) + C (a i),(hw _).add (Conv.C _)⟩
  refine ⟨y,?_,?_⟩
  · intro i
    change constantCoeff (w (.inr i) + C (a i)) = a i
    rw [map_add,hz,zero_add,constantCoeff_C]
  intro j
  apply Subtype.ext
  have hmap := MvPolynomial.map_eval₂Hom (RingHom.id (↥(convergent τ))) y
    (convergent τ).val.toRingHom (P j)
  exact hmap.trans ((recover hz ht a (P j)).symm.trans (he j))

end UniqueCFT.Rigidity.Approx
end
