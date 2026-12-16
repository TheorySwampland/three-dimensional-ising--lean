module

public import UniqueCFT.Entropy.Contact.Covariance

/-! Local action of fractional linear transformations on a planar
net. The same vacuum-preserving unitary acts on all bounded open
windows whose closures avoid the pole. No value at a pole is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Geometry.Wedge PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def PlanarFractional (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ A B C D : ℂ, A*D - B*C ≠ 0 →
    ∃ u : Motion H, u Ω = Ω ∧ ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E →
      (∀ z ∈ closure E, C*z + D ≠ 0) →
      M ((fun z => (A*z+B)/(C*z+D)) '' E) = conjugate u (M E)

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {A B C D : ℂ} {U V W : Set ℂ}

theorem PlanarFractional.charge (h : PlanarFractional Ω M) (hΩ : ‖Ω‖ = 1)
    (hd : A*D - B*C ≠ 0) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W)
    (ho : ∀ z ∈ closure (U ∪ V ∪ W), C*z + D ≠ 0) :
    let f := fun z => (A*z+B)/(C*z+D)
    chargeAt Ω (M (f '' U)) (join (M (f '' U)) (M (f '' V))) (M (f '' W)) =
      chargeAt Ω (M U) (join (M U) (M V)) (M W) := by
  obtain ⟨u,huΩ,he⟩ := h A B C D hd
  have hz {E : Set ℂ} (hs : E ⊆ U ∪ V ∪ W) : ∀ z ∈ closure E, C*z + D ≠ 0 :=
    fun z h => ho z (closure_mono hs h)
  dsimp only
  rw [he U hu hU (hz (subset_union_left.trans subset_union_left)),
    he V hv hV (hz (subset_union_right.trans subset_union_left)),
    he W hw hW (hz subset_union_right),← conjugate_join]
  simpa only [huΩ] using chargeAt_conjugate u hΩ (M U) (join (M U) (M V)) (M W)

end UniqueCFT.Entropy.Sweep
end
