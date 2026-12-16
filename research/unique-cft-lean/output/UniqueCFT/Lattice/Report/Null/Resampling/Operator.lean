module

public import UniqueCFT.Lattice.Report.Null.Resampling.Tensor
public import UniqueCFT.Lattice.Report.Null.Ascent

/-! Polynomial control of each real row survives finite extension of
the coefficient algebra. In particular a rapid sequence of inputs
still has rapid decay after applying the matching box kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling.RegularFamily

open QFTModel.Ising3D Instrument TensorProduct
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {T : Family Y A} (h : RegularFamily T)

theorem preserves : ((localRapid Y).tensor A).Preserves h.operator := by
  intro u hu
  refine ((localRapid Y).tensor_iff A).mpr fun l => ?_
  let b := Module.finBasis ℝ A
  let g := fun i k => coefficient (b.coord i) (u k)
  have hg (i) : g i ∈ (localRapid Y).sequences :=
    ((localRapid Y).tensor_iff A).mp hu (b.coord i)
  let L := fun i => l.comp (LinearMap.mulRight ℝ (b i))
  have he : (fun k => coefficient l (h.operator k (u k))) =
      ∑ i, fun k => (h (L i)).scalar k (g i k) := by
    funext k
    conv_lhs => rw [←reassemble b (u k)]
    simp only [map_sum,coefficient_operator,Finset.sum_apply]
    rfl
  rw [he]
  exact (localRapid Y).sequences.sum_mem fun i _ =>
    (h (L i)).preserves (g i) (hg i)

theorem polynomial (l : A →ₗ[ℝ] ℝ) (c : A) (p : ℕ) :
    ∃ d : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (f : ↥(localized Y)),
      gauge p (coefficient l (h.operator k (c ⊗ₜ[ℝ] f))) ≤
        D * (1+(k:ℝ))^d * gauge d f := by
  simp only [coefficient_operator]
  exact (h _).polynomial p

end UniqueCFT.Report.Null.Resampling.RegularFamily
end
