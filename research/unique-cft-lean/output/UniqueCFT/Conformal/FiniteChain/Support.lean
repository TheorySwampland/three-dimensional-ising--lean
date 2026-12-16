module

public import UniqueCFT.Conformal.FiniteChain.SupportImage

/-!
# Standard compression of an arbitrary vacuum vector

The same subspace works for the algebra and its commutant. Projecting
each vacuum orbit onto this subspace proves the two cyclicity statements
without identifying the full commutant of the compression.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Support

theorem cyclic_of_compression (A : VonNeumannAlgebra H) (Ω : H)
    {K : ClosedSubmodule ℂ H} (hΩ : Ω ∈ K) (hs : K ≤ orbit A Ω)
    (B : VonNeumannAlgebra K) (hb : ∀ X ∈ A, compressTo K X ∈ B) :
    Cyclic B (⟨Ω,hΩ⟩ : K) := by
  intro x
  let Q := K.toSubmodule.orthogonalProjectionOnto
  have hx : x.val ∈ closure ((orbitMap A Ω).range : Set H) := hs x.property
  have hq : Q x.val = x :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)
  rw [← hq]
  refine closure_mono ?_
    (image_closure_subset_closure_image Q.continuous ⟨x.val,hx,rfl⟩)
  rintro _ ⟨_,⟨Y,rfl⟩,rfl⟩
  exact ⟨⟨_, hb Y.val Y.property⟩,rfl⟩

/-- The canonical compression to the intersection of the vacuum orbits. -/
def corner (M : VonNeumannAlgebra H) (Ω : H) : Corner M Ω where
  K := space M Ω
  home := home M Ω
  algebra := algebra M Ω
  cyclic := cyclic_of_compression M Ω (home M Ω) inf_le_left _
    fun _ hX => compress_mem M Ω hX
  dual := cyclic_of_compression M.commutant Ω (home M Ω) inf_le_right _
    fun _ hY => compress_dual M Ω hY
  mem' := fun _ hx => compress_mem M Ω hx
  approx' := fun _ hy _ _ x _ he => approx_family M Ω hy x he
  preserve := preserve M Ω
  restrict' := fun _ hx => restrict_action M Ω hx

end Support

theorem nonempty_corner (M : VonNeumannAlgebra H) (Ω : H) : Nonempty (Corner M Ω) :=
  ⟨Support.corner M Ω⟩

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
