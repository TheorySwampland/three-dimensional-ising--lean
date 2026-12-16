module

public import UniqueCFT.Lattice.Contact.LayerJoint
public import UniqueCFT.Lattice.Contact.LayerPair

/-! Pinning the terminal set to one common plus sign on both layers
realizes the normalized residual wired connection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (D : Finset V) (k : V → ℝ) {J : Finset V}

theorem pinned_layer_partition (hJ : J ⊆ D) (hj : J.Nonempty) :
    (∑ S ∈ D.powerset, pinnedResidual g D k J S) =
      2 * layerFactor D k * layerSum (network g D k) (fun θ => jointPlus J (jointSpin θ)) := by
  rw [mul_assoc, layer_expansion g D k (jointPlus J) (jointPlus_local hJ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : J ⊆ S
  · simp only [pinnedResidual, jointPlus_sector, hs, ↓reduceIte]
    rw [← spinAvg_plus _ _ hj]
    ring
  · simp [pinnedResidual, jointPlus_sector, hs, spinAvg]

theorem pinned_layer_sum {x : V} (hx : x ∈ D) (hJ : J ⊆ D) (hj : J.Nonempty) :
    pinnedSum g D k x J = 2 * layerFactor D k *
      layerSum (network g D k) (fun θ => jointPlus J (jointSpin θ) * jointSpin θ x) := by
  have hu := layer_expansion g D k (fun f => jointPlus J f * f x)
    (fun f f' he => by rw [jointPlus_local hJ f f' he, he x hx])
  rw [mul_assoc, hu, Finset.mul_sum, pinnedSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : J ⊆ S
  · by_cases hxs : x ∈ S
    · simp only [pinnedResidual, jointPlus_sector, hs, hxs, ↓reduceIte]
      simp only [onSector, hxs, ↓reduceIte]
      have he := spinAvg_plus_pair (doubled g) S x hj
      rw [mul_right_comm (_ * fkWiredZ _ _ _) _ (fkWiredConnection _ _ _ _),
        mul_assoc _ (fkWiredZ _ _ _), ← he]
      ring
    · simp [pinnedResidual, onSector, hs, hxs, spinAvg]
  · simp [pinnedResidual, jointPlus_sector, hs, spinAvg]

/-- The two-layer spin readout equals the actual normalized connection,
with no scale or ferromagnetic assumption on the residual overlap field. -/
theorem pinned_layer_identity {x : V} (hx : x ∈ D) (hJ : J ⊆ D) (hj : J.Nonempty) :
    pinnedSum g D k x J / (∑ S ∈ D.powerset, pinnedResidual g D k J S) =
      (plusMean (network g D k) (bothSheets J) (true, x) +
       plusMean (network g D k) (bothSheets J) (false, x)) / 2 := by
  rw [pinned_layer_sum g D k hx hJ hj, pinned_layer_partition g D k hJ hj,
    mul_div_mul_left _ _ (mul_pos (by norm_num) (layerFactor_pos D k)).ne',
    layerSum_jointPlus_ratio]

end UniqueCFT.Contact
end
