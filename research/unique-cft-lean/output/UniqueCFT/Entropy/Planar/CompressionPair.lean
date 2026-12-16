module

public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Entropy.WordDouble

/-!
# Closed relations on two vectors

A closed subspace of the doubled Hilbert space that is invariant under
each diagonal generator and its adjoint is invariant under the diagonal
action of the whole generated von Neumann algebra. This form of the
bicommutant argument transports identities on two vectors directly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open PulseWord.Algebra Set
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Operators H} {a : H →L[ℂ] H}

theorem mem_dual_selfAdjoint (hs : ∀ x ∈ X, IsSelfAdjoint x) :
    a ∈ dual X ↔ a ∈ X.centralizer := by
  rw [mem_dual]
  constructor
  · exact fun h x hx => h _ (.inl hx)
  · intro h x hx
    rcases hx with hx | hx
    · exact h x hx
    · have hx' := mem_star.mp hx
      have he := (hs _ hx').star_eq
      rw [star_star] at he
      exact h x (he.symm ▸ hx')

theorem preserve_relation (hs : ∀ x ∈ X, IsSelfAdjoint x)
    {K : Submodule ℂ (Double.Space H)} (hK : IsClosed (K : Set (Double.Space H)))
    (h : ∀ x ∈ X, ∀ v ∈ K, Double.diag x v ∈ K) (ha : a ∈ (dual X).commutant) :
    ∀ v ∈ K, Double.diag a v ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  have hcc : a ∈ X.centralizer.centralizer :=
    fun _ hb => VonNeumannAlgebra.mem_commutant_iff.mp ha _ ((mem_dual_selfAdjoint hs).mpr hb)
  have hc : K.starProjection * Double.diag a = Double.diag a * K.starProjection := by
    apply Double.lift_commutation hcc
    intro x hx
    apply ContinuousLinearMap.ext
    intro u
    apply Submodule.eq_starProjection_of_mem_orthogonal
      (h x hx _ (K.starProjection_apply_mem u))
    change Double.diag x u - Double.diag x (K.starProjection u) ∈ Kᗮ
    rw [← map_sub]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [← Double.adjoint_pair, (hs x hx).star_eq]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal u)
      _ (h x hx v hv)
  intro v hv
  apply (Submodule.starProjection_eq_self_iff (K := K)).mp
  rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hv]

end UniqueCFT.Entropy.Planar

end
