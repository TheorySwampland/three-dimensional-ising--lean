module

public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Conformal.Spectrum.Generate

/-! Translation covariance of the magnetic net in physical and null coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D UniqueCFT.Geometry

variable (R : WightmanFamily 2)

def translateLetter (p : Point 2) : RealTest ≃ RealTest where
  toFun := shift p
  invFun := shift (-p)
  left_inv := fun f => by simp only [← Function.comp_apply (f := shift _),
    ← shift_add, neg_add_cancel, shift_zero, id_eq]
  right_inv := fun f => by simp only [← Function.comp_apply (f := shift _),
    ← shift_add, add_neg_cancel, shift_zero, id_eq]

theorem translation_relabel (p : Point 2) :
    Relabel R (translationUnitary R p) (translateLetter p) :=
  translation_vector R p

theorem localAlg_translation (p : Point 2) (O : Set (Point 2)) :
    Wedge.conjugate (translationUnitary R p) (localAlg R O) =
      localAlg R ((fun x => x+p) '' O) := by
  apply (translation_relabel R p).localAlg
  intro f
  exact supported_precompose (Homeomorph.addRight p) (f := f) (f' := translateLetter p f)
    (fun _ => rfl)

theorem shift_nullFrame (a : Wedge.Point) (S : Set Wedge.Point) :
    Diamond.nullFrame ⁻¹' Wedge.shifted a S =
      (fun x => x + -Diamond.nullFrame.symm a) '' (Diamond.nullFrame ⁻¹' S) := by
  ext x
  constructor
  · intro hx
    refine ⟨x + Diamond.nullFrame.symm a,?_,by simp⟩
    rwa [Set.mem_preimage,map_add,ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨y,hy,rfl⟩
    change Diamond.nullFrame (y + -Diamond.nullFrame.symm a) + a ∈ S
    rwa [map_add,map_neg,ContinuousLinearEquiv.apply_symm_apply,add_assoc,neg_add_cancel,add_zero]

theorem covariant (he : EssentialFields R) :
    (Diamond.wedgeTranslation R).Covariant (net R he).alg := by
  intro a S B
  rw [net_alg, shift_nullFrame, ← localAlg_translation,Wedge.mem_conjugate]
  change translation R (- -Diamond.nullFrame.symm a) * B *
    translation R (-Diamond.nullFrame.symm a) ∈ _ ↔
    translation R (Diamond.nullFrame.symm a) * B * translation R (Diamond.nullFrame.symm (-a)) ∈ _
  rw [neg_neg,map_neg]
  rfl

end UniqueCFT.GNS.Spectrum.Edge
end
