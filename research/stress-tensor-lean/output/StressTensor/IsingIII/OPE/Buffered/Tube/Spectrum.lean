module

public import QFTInfra.WightmanAxiom.JointField
public import UniqueCFT.Field.Ordered.TailMomentum

/-! The spectral condition on each ordered list of labels determines
the full frequency support, including the zero total momentum condition.
At degree zero the full spectral region is the entire frequency space. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- The canonical frequency distribution of an ordered joint test has
the prescribed support, using just the joint difference-variable axiom. -/
theorem joint_spectrum {Label : Type*} {W : JointDistribution 2 Label}
    (hs : JointSpectralSupport W) (n : ℕ) (l : Fin n → Label) :
    HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
      (osiiCanonicalFrequencyDistribution (W n l)) := by
  cases n with
  | zero =>
    intro f hf
    have hzero : f = 0 := by
      apply SchwartzMap.ext
      intro p
      change f p = 0
      by_contra hp
      apply hf p hp
      constructor
      · intro y _
        apply Finset.sum_nonneg
        intro i _
        exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
      · ext μ
        simp [section43TotalMomentumFlat]
    rw [hzero, map_zero]
  | succ k =>
    obtain ⟨w,hr,hcone⟩ := hs k l
    simp only [UniqueCFT.GNS.closedFuture_eq_forward] at hcone
    let S : OSIIReducedForwardTubeBoundarySpectralData 2 k :=
      ⟨w, rToE_canonicalFrequency_support_of_reduced_spectrum w hcone⟩
    intro ψ hψ
    obtain ⟨φ,rfl⟩ := physicsFourierFlatCLM_surjective ((k + 1) * (2 + 1)) ψ
    let f := OSReconstruction.unflattenSchwartzNPoint (d := 2) φ
    have hflat : _root_.flattenSchwartzNPoint (d := 2) f = φ := by
      apply SchwartzMap.ext
      intro p
      change φ ((flattenCLEquivReal (k + 1) (2 + 1))
        ((flattenCLEquivReal (k + 1) (2 + 1)).symm p)) = φ p
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hz := S.toSpectralData.fullFrequencyDistribution_support (physicsFourierFlatCLM φ) hψ
    rw [← hflat, OSIIReducedForwardTubeSpectralData.fullFrequencyDistribution_physicsFourier,
      OSIIReducedForwardTubeBoundarySpectralData.toSpectralData_reducedBoundaryDistribution] at hz
    rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
    change W (k + 1) l f = 0
    obtain ⟨g,hg,hw⟩ := hr f
    have he : g = diffVarReduction 2 k f := SchwartzMap.ext hg
    rw [hw, he]
    exact hz

#check @joint_spectrum
#print axioms joint_spectrum

end StressTensor.IsingIII.OPE.Buffered.Tube
