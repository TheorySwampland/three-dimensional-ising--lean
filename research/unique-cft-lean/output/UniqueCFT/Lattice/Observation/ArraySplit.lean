module

public import UniqueCFT.Lattice.Observation.ContractField

/-!
A single full signal and an arbitrary Hilbert decomposition into exterior
and local directions. A zero interior projection permits dropping that
site from the local likelihood, including when the outer signal is nonzero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Gaussian Overlap Erasure Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {B E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D I : Finset Site} (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))

theorem exterior_inputSignal (a : ↥I → E) :
    exterior L (inputSignal a) = inputSignal (exterior L a) := by
  funext σ
  simp only [exterior, inputSignal, Signal.linear, Gaussian.split, map_sum, map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_sum, Prod.smul_fst]

theorem interior_inputSignal (a : ↥I → E) (U : Finset ↥I)
    (ha : ∀ k ∉ U, interiorSignal L a k = 0) :
    interiorSignal L (inputSignal a) =
      Signal.linear (fun k : ↥U => interiorSignal L a k.val) (spin Subtype.val) := by
  funext σ
  have he : interiorSignal L (inputSignal a) σ =
      ∑ i, DSS.sgn (σ i) • interiorSignal L a i := by
    simp only [interiorSignal, inputSignal, Signal.linear, spin, id_eq, Gaussian.split,
      map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.snd_sum, Prod.smul_snd]
  rw [he, ← Finset.sum_subset (Finset.subset_univ U)
    (fun i _ hi => by rw [ha i hi, smul_zero]),
    Finset.sum_subtype U (p := fun i => i ∈ U) (fun _ => Iff.rfl)]
  rfl

/-- The likelihood of all sites splits into the full exterior likelihood
and the conditional likelihood of just the active interior sites. -/
theorem interiorDensity_inputSignal (a : ↥I → E) (U : Finset ↥I)
    (ha : ∀ k ∉ U, interiorSignal L a k = 0) :
    interiorDensity L (gridPrior I) (inputSignal a) =
      conditionalDensity (exteriorPrior (exterior L a))
        (Signal.linear (fun k : ↥U => interiorSignal L a k.val) (spin Subtype.val)) := by
  rw [interiorDensity, exterior_inputSignal, interior_inputSignal L a U ha]
  rfl

theorem interior_extend (v : ↥D → E) (S : Finset ↥D)
    (hv : ∀ i ∉ S, interiorSignal L v i = 0) (j : ↥D) :
    extendDirection (fun i : ↥S => interiorSignal L v i.val) j = interiorSignal L v j := by
  by_cases hj : j ∈ S
  · exact extendDirection_apply _ ⟨j, hj⟩
  · simp [extendDirection, hj, hv j hj]

/-- Model field update in the two observation coordinates. -/
theorem field_split (v : ↥D → E) (S : Finset ↥D)
    (hv : ∀ i ∉ S, interiorSignal L v i = 0) :
    updated (field id (exterior L v)) (Subtype.val : ↥S → ↥D)
      (fun i => interiorSignal L v i.val) ∘ Gaussian.split L = field id v := by
  funext y j
  rw [Function.comp_apply, updated, Pi.add_apply, field_id, field_subtype,
    interior_extend L v S hv, field_id, ← L.inner_map_map (v j) y, WithLp.prod_inner_apply]
  rfl

/-- Splitting the two reports preserves their total squared dose. -/
theorem dose_split (v : ↥D → E) (S : Finset ↥D)
    (hv : ∀ i ∉ S, interiorSignal L v i = 0) (j : ↥D) :
    ‖exterior L v j‖ ^ 2 +
      ‖extendDirection (fun i : ↥S => interiorSignal L v i.val) j‖ ^ 2 = ‖v j‖ ^ 2 := by
  rw [interior_extend L v S hv, ← L.norm_map (v j), WithLp.prod_norm_sq_eq_of_L2]
  rfl

end UniqueCFT.Observation.Gibbs
end
