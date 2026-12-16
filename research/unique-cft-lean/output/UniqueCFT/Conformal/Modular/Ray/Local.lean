module

public import UniqueCFT.Conformal.Modular.Ray.Reverse
public import UniqueCFT.Conformal.Modular.Ray.Ambient
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical

/-!
# A cyclic local overlap and a separating ambient region

The inner overlap need not be invariant under the translation. It is
enough for one translate to fit in the same algebra. The common ambient
algebra supplies the separating vector that makes real-space inclusion
detect algebra inclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Geometry.Wedge Diamond.Domain UniqueCFT.Modular.Inclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {M B L : VonNeumannAlgebra E} {U : Flow (Motion E)}
    {A : TubeAxis E} {z : ℝ}

theorem cyclic_anti (hb : B ≤ M) (h : Cyclic M.commutant Ω) : Cyclic B.commutant Ω := by
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨Y,rfl⟩
  have he : Y.val ∈ B.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun P hP =>
    VonNeumannAlgebra.mem_commutant_iff.mp Y.property _ (hb hP)
  exact ⟨⟨_,he⟩,rfl⟩

theorem local_inclusion (h : StandardAt M Ω) (ht : ∀ s : ℝ, ∀ x, A.act s x = U s x)
    (hs : ∀ s t : ℝ, unitary (standard h.1 h.2) s * U t =
      U (Real.exp s*t) * unitary (standard h.1 h.2) s)
    (hz : 0 ≤ z) (hΩ : U z Ω = Ω)
    (hb : B ≤ M) (hc : Cyclic B Ω) (hi : conjugate (U z) B ≤ M) :
    localSpace (conjugate (U z) M) Ω ≤ localSpace M Ω := by
  let T := standard hc (cyclic_anti hb h.2)
  have hi' : T.toClosedSubmodule ≤ (standard h.1 h.2).toClosedSubmodule :=
    localSpace_mono hb Ω
  have hl (y : E) (hy : y ∈ T.toClosedSubmodule) : U z y ∈ localSpace M Ω := by
    have he := (localSpace_covariant (U z) B Ω y).mp hy
    rw [hΩ] at he
    exact localSpace_mono hi Ω he
  intro x hx
  obtain ⟨y,rfl⟩ := (U z).surjective x
  have he := localSpace_covariant (U z) M Ω y
  rw [hΩ] at he
  exact invariant_of_scale ht hs hz hi' hl y (he.mpr hx)

theorem algebra_inclusion (h : StandardAt M Ω)
    (ht : ∀ s : ℝ, ∀ x, A.act s x = U s x)
    (hs : ∀ s t : ℝ, unitary (standard h.1 h.2) s * U t =
      U (Real.exp s*t) * unitary (standard h.1 h.2) s)
    (hz : 0 ≤ z) (hΩ : U z Ω = Ω)
    (hb : B ≤ M) (hc : Cyclic B Ω) (hi : conjugate (U z) B ≤ M)
    (hL : Cyclic L.commutant Ω) (hm : M ≤ L) (ho : conjugate (U z) M ≤ L) :
    conjugate (U z) M ≤ M :=
  inclusion_of_space hL ho hm (local_inclusion h ht hs hz hΩ hb hc hi)

end UniqueCFT.Modular.Reverse
end
