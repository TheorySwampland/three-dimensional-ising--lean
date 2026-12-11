module

public import NonGaussianQFT.Mirror.Finite
public import NonGaussianQFT.Energy.Reflection
import NonGaussianQFT.Grid.Limit

/-! Exhaust the lattice by domains invariant under a reflection through the
middle of a layer of bonds and pass the finite pairing to the free state. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter
open scoped Topology

/-- Adjoin the reflected image to each member of the finite-set exhaustion. -/
private def double (i : Fin 3) (S : Finset Site) : Bond.Domain i where
  sites := S ∪ S.image (Bond.site i)
  stable x := by
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | ⟨z, hz, he⟩)
      · exact Or.inr ⟨_, hx, Bond.invol _ _⟩
      · exact Or.inl ((show Function.Involutive (Bond.site i) from Bond.invol i).injective he ▸ hz)
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl (by simpa using hz)

/-- Reflection positivity with the mirror halfway between the layers
`x i = -1` and `x i = 0`. -/
theorem cov_bond_nonneg (ν : CriticalState) (i : Fin 3) (u : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) :
    0 ≤ cov ν u (shift (Pi.single i (-1)) (mirror i u)) := by
  simp only [cov_eq, support_shift, support_mirror, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, shift_apply, add_sub_cancel_right, mirror_apply, reflectSite_invol]
  have hex (T : Finset Site) : ∀ᶠ S : Finset Site in atTop, T ⊆ (double i S).sites := by
    filter_upwards [eventually_ge_atTop T] with S hS
    exact Finset.Subset.trans hS Finset.subset_union_left
  have hpair (x y : Site) := Grid.tendsto_G_of_exhaustion ν hex x (Bond.site i y)
  apply ge_of_tendsto (tendsto_finsetSum u.support fun x _ =>
    tendsto_finsetSum u.support fun y _ => (hpair x y).const_mul (u x * u y))
  exact Eventually.of_forall fun S => (double i S).pairing_nonneg u hu

/-- A single pairing for both parities of the distance across a mirror. -/
theorem cov_reflect_shift_nonneg (ν : CriticalState) (i : Fin 3) (d : ℤ) (hd : d = 0 ∨ d = 1)
    (u : Profile) (hu : ∀ x ∈ u.support, 0 ≤ x i) :
    0 ≤ cov ν u (shift (Pi.single i (-d)) (mirror i u)) := by
  rcases hd with rfl | rfl
  · simpa using cov_mirror_nonneg ν i u hu
  · exact cov_bond_nonneg ν i u hu

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
