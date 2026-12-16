module

public import UniqueCFT.Conformal.Spectrum.Transport
public import UniqueCFT.Conformal.Diamond.NullFrame

/-! Ordinary spacetime translations act on the additive completion
with the same preimage convention as on the input net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge QFTInfra.WightmanAxiom Set

theorem spacelike_translate (a p q : Point) :
    spacelike p q ↔ spacelike (p+a) (q+a) := by
  simp only [spacelike,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

theorem shifted_eq (a : Point) (S : Set Point) :
    shifted (-a) S = Homeomorph.addRight a '' S := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  change x + -a ∈ S ↔ x - a ∈ S
  rw [sub_eq_add_neg]

variable (R : WightmanFamily 2) {N : Net (space R)}

theorem translate (hc : (Diamond.wedgeTranslation R).Covariant N.alg) (a : Point)
    (S : Set Point) :
    conjugate (translationUnitary R (Diamond.nullFrame.symm a)) (N.alg S) =
      N.alg (Homeomorph.addRight a '' S) := by
  rw [Diamond.conjugate_net R hc,ContinuousLinearEquiv.apply_symm_apply,shifted_eq]

theorem move (hc : (Diamond.wedgeTranslation R).Covariant N.alg) (a : Point) (S : Set Point) :
    conjugate (translationUnitary R (Diamond.nullFrame.symm a)) ((net N).alg S) =
      (net N).alg (Homeomorph.addRight a '' S) :=
  conjugate_net (e := Homeomorph.addRight a) (spacelike_translate a)
    (fun V _ => translate R hc a V) S

theorem covariant (hc : (Diamond.wedgeTranslation R).Covariant N.alg) :
    (Diamond.wedgeTranslation R).Covariant (net N).alg := by
  intro a S B
  have he := move R hc (-a) S
  rw [← shifted_eq,neg_neg,map_neg] at he
  rw [← he,mem_conjugate]
  change translation R (- -Diamond.nullFrame.symm a) * B *
    translation R (-Diamond.nullFrame.symm a) ∈ _ ↔
    translation R (Diamond.nullFrame.symm a) * B * translation R (Diamond.nullFrame.symm (-a)) ∈ _
  rw [neg_neg,map_neg]

end UniqueCFT.GNS.Spectrum.Completion
end
