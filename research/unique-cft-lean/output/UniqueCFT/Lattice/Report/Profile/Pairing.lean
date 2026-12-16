module

public import UniqueCFT.Lattice.Report.Profile.PairScheme

/-! A stationary finite-ring vacuum and an equivariant marking
produce one bilinear pairing, independent of the later jet tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Null Arc Null.Resampling Rigidity.Profile Radial
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {A Y E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    [AddCommGroup E] [Module ℝ E] [Module A E] [IsScalarTower ℝ A E] [FiniteDimensional ℝ E]
    {ℓ : Local A Y →ₗ[A] A} {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E}
    {b : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {n : ℕ} {T : Reading b n Y} {φ ψ : Y → Y}

theorem pair_limit (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q)
    (ho : Odd n) (hn : 2 ≤ n)
    (hℓ : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ ℓ)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local A Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA A Y i - 1)^N) X)))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (C v) ∈ extended b w a q)
    (x : Point (Fin 3)) (hx : x ≠ 0) : ∃ H, PairLimit ℓ J C n x H := by
  let _ := inducedGroup E
  let _ := inducedSpace E
  apply PairLimit.exists_of_readings
  intro u v l
  refine pair_reading l ?_ hx u v
  refine table_scheme h hq ho hn (MeanContinuous.scalar (ℓ := ℓ) hℓ.continuous) ?_ hs ?_ hJ hJ
  · intro X hX
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill X hX,map_zero]
  intro X
  rw [markToMean_apply,markToMean_apply,hℓ.invariant]
  rfl

end UniqueCFT.Report.Profile
end
