module

public import UniqueCFT.Analysis.Rigidity.Arc.Curve
public import UniqueCFT.Analysis.Rigidity.Arc.Normalize

/-! Follow a specified nonzero nonunit through a curve and then
through its normalization. The resulting homomorphism is local on the
original domain and the distinguished function survives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

variable {D : Type} [CommRing D] [Algebra ℂ D] [IsDomain D]
    [IsNoetherianRing D] [IsLocalRing D] {h : D}

theorem curve_branch
    (hr : ∀ x : D, ∃ c : ℂ, x - algebraMap ℂ D c ∈ maximalIdeal D)
    (hh : h ≠ 0) (hn : ¬ IsUnit h) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : IsDomain B)
      (_ : IsDiscreteValuationRing B) (f : D →ₐ[ℂ] B), IsLocalHom f ∧
      f h ≠ 0 ∧ ¬ IsUnit (f h) ∧
      ∀ y : B, ∃ c : ℂ, y - algebraMap ℂ B c ∈ maximalIdeal B := by
  obtain ⟨I,hi,hl,hd,hf,hz,hu,hr'⟩ := curve hr hh hn
  obtain ⟨B,hB,hC,hD,hv,f,hf',hin,hr''⟩ := exists_dvr (D ⧸ I)
    (Ideal.Quotient.mk I h) hz hu hr'
  let g : D →ₐ[ℂ] B := f.comp (Ideal.Quotient.mkₐ ℂ I)
  have hg : IsLocalHom g :=
    ⟨fun x hx => isUnit_of_map_unit (Ideal.Quotient.mk I) x (isUnit_of_map_unit f _ hx)⟩
  exact ⟨B,hB,hC,hD,hv,g,hg,(map_ne_zero_iff f hin).mpr hz,
    fun he => hn (isUnit_of_map_unit g h he),hr''⟩

end UniqueCFT.Rigidity.Arc
end
