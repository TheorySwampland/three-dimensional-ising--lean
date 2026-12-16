module

public import UniqueCFT.Conformal.Spectrum.Completion
public import UniqueCFT.Entropy.Planar.Equivalence

/-! Symmetries of the input on open regions act on the additive
completion. The same argument handles unitary and antiunitary symmetries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Entropy.Planar Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N Q : Net H} {F : VonNeumannAlgebra H ≃o VonNeumannAlgebra H} {e : Point ≃ₜ Point}

def transport (F : VonNeumannAlgebra H ≃o VonNeumannAlgebra H) (e : Point ≃ₜ Point)
    (Q : Net H) : Net H where
  alg S := F (Q.alg (e ⁻¹' S))
  mono := fun _ _ hs => F.monotone (Q.mono (preimage_mono hs))
  generate S T ho ht := by
    apply F.le_symm_apply.mp
    apply Q.generate _ _ (ho.preimage e.continuous)
    intro x hx
    obtain ⟨V,hv,hm,he⟩ := ht (e x) hx
    exact ⟨_,hv.preimage e.continuous,hm,F.le_symm_apply.mpr he⟩

structure Symmetry (N : Net H) (F : VonNeumannAlgebra H ≃o VonNeumannAlgebra H)
    (e : Point ≃ₜ Point) : Prop where
  commute : ∀ A, F A.commutant = (F A).commutant
  space : ∀ p q, spacelike p q ↔ spacelike (e p) (e q)
  image : ∀ S, IsOpen S → F (N.alg S) = N.alg (e '' S)

theorem Symmetry.pull (h : Symmetry N F e) (S : Set Point) (ho : IsOpen S) :
    F (N.alg (e ⁻¹' S)) = N.alg S := by
  rw [h.image _ (ho.preimage e.continuous),image_preimage_eq _ e.surjective]

theorem Symmetry.symm (h : Symmetry N F e) : Symmetry N F.symm e.symm where
  commute A := by
    apply F.injective
    rw [OrderIso.apply_symm_apply,h.commute,OrderIso.apply_symm_apply]
  space p q := by simpa only [Homeomorph.apply_symm_apply] using (h.space (e.symm p) (e.symm q)).symm
  image S ho := by
    apply F.injective
    rw [OrderIso.apply_symm_apply, e.image_symm,h.pull S ho]

theorem Symmetry.relative (h : Symmetry N F e) (hq : Relative N Q) :
    Relative N (transport F e Q) := by
  intro S U ho hu hs
  have hm := hq (e ⁻¹' S) (e ⁻¹' U) (ho.preimage e.continuous) (hu.preimage e.continuous)
    (fun x hx y hy => (h.space x y).mpr (hs _ hx _ hy))
  have ht := F.monotone hm
  rw [h.commute,h.pull U hu] at ht
  exact ht

theorem Symmetry.le (h : Symmetry N F e) (S : Set Point) :
    F ((net N).alg S) ≤ (net N).alg (e '' S) := by
  have hm := (h.relative (net_relative N)).le (e '' S)
  change F ((net N).alg (e ⁻¹' (e '' S))) ≤ _ at hm
  rwa [preimage_image_eq _ e.injective] at hm

theorem Symmetry.net_image (h : Symmetry N F e) (S : Set Point) :
    F ((net N).alg S) = (net N).alg (e '' S) := by
  refine le_antisymm (h.le S) ?_
  have ht := h.symm.le (e '' S)
  rw [e.image_symm,preimage_image_eq _ e.injective] at ht
  exact F.symm_apply_le.mp ht

theorem conjugate_net {u : Motion H}
    (h : ∀ p q, spacelike p q ↔ spacelike (e p) (e q))
    (hu : ∀ S, IsOpen S → conjugate u (N.alg S) = N.alg (e '' S)) (S : Set Point) :
    conjugate u ((net N).alg S) = (net N).alg (e '' S) := by
  have hs : Symmetry N (representation u) e :=
    ⟨fun A => (represent_commutant u A).symm,h,hu⟩
  exact hs.net_image S

end UniqueCFT.GNS.Spectrum.Completion
end
