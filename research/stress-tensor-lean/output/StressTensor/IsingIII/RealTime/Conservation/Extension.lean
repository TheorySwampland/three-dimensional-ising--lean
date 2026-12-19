module

public import StressTensor.IsingIII.RealTime.Test

/-! From equality of heat matrix elements to a finite linear identity
of fields on the full smooth domain. Each fixed output row is bounded
on the original space, and every input band lies in the heat range. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (energy hasDerivAt_energy)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2} {s t : ℝ}
    {P Q : PointMatrix R} {f g : 𝓢(Point 2, ℂ)} {η : GNS.space R}

theorem heat_ext (hs : 0 < s) {u v : GNS.space R}
    (he : ∀ ξ, ⟪(timeHeat R).T s ξ, u⟫_ℂ = ⟪(timeHeat R).T s ξ, v⟫_ℂ) : u = v := by
  apply Band.heat_injective (spectrum R) hs.le
  apply ext_inner_left ℂ
  intro ξ
  rw [← heat_inner (spectrum R) hs.le, ← heat_inner (spectrum R) hs.le]
  exact he ξ

theorem row_ext (ht : 0 < t) {A B : GNS.space R →L[ℂ] GNS.space R}
    (he : ∀ ξ, A ((timeHeat R).T t ξ) = B ((timeHeat R).T t ξ)) : A = B := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hs := Band.hasSum_proj (spectrum R) ξ
  refine (A.hasSum hs).unique ((B.hasSum hs).congr_fun fun n => ?_)
  change A (project R n ξ) = B (project R n ξ)
  rw [← heat_undo n ht.le, he]

theorem field_sum_of_heat {ι : Type*} [Fintype ι] (P : PointMatrix R) (f : 𝓢(Point 2, ℂ))
    (Q : ι → PointMatrix R) (g : ι → 𝓢(Point 2, ℂ)) (hs : 0 < s) (ht : 0 < t)
    (he : ∀ ξ ζ, ⟪(timeHeat R).T s ξ, P.field f ((timeHeat R).T t ζ)⟫_ℂ =
      ∑ i, ⟪(timeHeat R).T s ξ, (Q i).field (g i) ((timeHeat R).T t ζ)⟫_ℂ)
    (hη : Smooth R η) :
    P.field f η = ∑ i, (Q i).field (g i) η := by
  have hvec (ζ : GNS.space R) :
      P.field f ((timeHeat R).T t ζ) = ∑ i, (Q i).field (g i) ((timeHeat R).T t ζ) := by
    refine heat_ext hs (fun ξ => ?_)
    rw [inner_sum]
    exact he ξ ζ
  have hrow (m : ℕ) : P.row m f = ∑ i, (Q i).row m (g i) := by
    apply row_ext ht
    intro ζ
    have hz : Smooth R ((timeHeat R).T t ζ) := smooth_heat (spectrum R) ht ζ
    rw [← P.field_row _ hz, hvec, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => (Q i).field_row (g i) hz m
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  change project R m _ = project R m _
  rw [P.field_row _ hη, hrow, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => ((Q i).field_row (g i) hη m).symm

theorem field_eq_of_heat (hs : 0 < s) (ht : 0 < t)
    (he : ∀ ξ ζ, ⟪(timeHeat R).T s ξ, P.field f ((timeHeat R).T t ζ)⟫_ℂ =
      ⟪(timeHeat R).T s ξ, Q.field g ((timeHeat R).T t ζ)⟫_ℂ)
    (hη : Smooth R η) : P.field f η = Q.field g η := by
  have h := field_sum_of_heat P f (fun _ : Fin 1 => Q) (fun _ => g) hs ht
    (fun ξ ζ => by simpa using he ξ ζ) hη
  simpa using h

end StressTensor.IsingIII.RealTime.Conservation
end
