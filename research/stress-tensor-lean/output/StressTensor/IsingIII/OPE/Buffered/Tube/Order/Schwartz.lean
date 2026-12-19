module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary

/-! The scalar Fourier–Laplace boundary theorem applies to arbitrary
Schwartz tests. Flattening preserves volume and the approach direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {n : ℕ}

/-- The spectral tube extension recovers its spacetime distribution on
the full Schwartz space. -/
theorem point_hasBoundaryValue {D : Test 2 n →L[ℂ] ℂ}
    (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
      (osiiCanonicalFrequencyDistribution D)) :
    HasBoundaryValue (point D) D := by
  intro f η hη
  let e := flattenCLEquivReal n (2 + 1)
  let g := OSReconstruction.flattenSchwartzNPoint (d := 2) f
  have he : e η ∈ ForwardConeFlat 2 n :=
    ⟨η, (IsingI.forwardDirection_iff η).mp hη, rfl⟩
  have hs : HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      (osiiCanonicalFrequencyDistribution D) :=
    fun φ hφ => hD φ (fun p hp hr => hφ p hp hr.1)
  have hsal : IsSalientCone (ForwardConeFlat 2 n) := rToEForwardConeFlat_salient n
  have ht := fourierLaplaceExtMultiDim_boundaryValue (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n) (cone n) hsal
    ⟨e η, he⟩ (osiiCanonicalFrequencyDistribution D) hs (e η) he g
  have hg : osiiFlatReducedBoundaryDistribution D g = D f := by
    change D (OSReconstruction.unflattenSchwartzNPoint (d := 2) g) = D f
    apply congrArg D
    apply SchwartzMap.ext
    intro x
    exact congrArg f (e.symm_apply_apply x)
  rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM, hg] at ht
  refine ht.congr fun ε => ?_
  rw [integral_flatten_change_of_variables n (2 + 1)]
  apply integral_congr_ae
  filter_upwards with x
  have hx : g (flattenCLEquivReal n (2 + 1) x) = f x := congrArg f (e.symm_apply_apply x)
  exact congrArg₂ (· * ·) (fourierLaplaceExtMultiDim_eq_ext (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n) (cone n) hsal
    (osiiCanonicalFrequencyDistribution D) (flattenCLEquiv n (2 + 1) (approach x η ε))) hx

#check @point_hasBoundaryValue
#print axioms point_hasBoundaryValue

end StressTensor.IsingIII.OPE.Buffered.Tube
end
