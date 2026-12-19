module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Point

/-! Strong boundary values back in spacetime coordinates. In particular
the scalar branch is the unique holomorphic function with the specified
boundary values on compact tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

private theorem flatten_integral [CompleteSpace H] (g : Momentum n → H) :
    (∫ x, g x) = ∫ y, g (flattenCLEquivReal n (2+1) y) := by
  have he : ⇑(flattenCLEquivReal n (2+1)) = ⇑(flattenMeasurableEquiv n (2+1)) := by
    funext y i
    rw [flattenCLEquivReal_apply, flattenMeasurableEquiv_apply]
  rw [he]
  exact ((flattenMeasurableEquiv_measurePreserving n (2+1)).integral_comp' g).symm

private theorem test_flat (f : Test 2 n) :
    test n (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) f)) = f := by
  rw [test, ContinuousLinearMap.comp_apply, physicsFourierFlatInvCLM_left]
  apply SchwartzMap.ext
  intro x
  change f ((flattenCLEquivReal n (2+1)).symm ((flattenCLEquivReal n (2+1)) x)) = f x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem point_limit [CompleteSpace H] (V : Test 2 n →L[ℂ] H)
    (hs : ∀ u : H, HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      ((innerSL ℂ u).comp (V.comp (test n))))
    (f : Test 2 n) (hf : HasCompactSupport (⇑f)) (η : Config 2 n) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 n, f x • point V (approach x η ε))
      (𝓝[>] 0) (𝓝 (V f)) := by
  let e := flattenCLEquivReal n (2+1)
  let g := OSReconstruction.flattenSchwartzNPoint (d := 2) f
  have hg : HasCompactSupport (⇑g) := hf.comp_homeomorph e.symm.toHomeomorph
  have ht := value_boundary _ (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    (cone n) (rToEForwardConeFlat_salient n) (V.comp (test n)) hs (e η)
    ⟨η,(IsingI.forwardDirection_iff η).mp hη,rfl⟩ g hg
  rw [ContinuousLinearMap.comp_apply, show test n (physicsFourierFlatCLM g) = f from test_flat f] at ht
  refine ht.congr fun ε => ?_
  rw [flatten_integral]
  apply integral_congr_ae
  filter_upwards with x
  have he : g (flattenCLEquivReal n (2+1) x) = f x :=
    congrArg f (e.symm_apply_apply x)
  rw [he, point_eq_value]
  congr 2

theorem point_boundary {D : Test 2 n →L[ℂ] ℂ}
    (hs : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
      (osiiCanonicalFrequencyDistribution D)) :
    UniqueCFT.Tube.Boundary (point D) D := by
  refine ⟨point_differentiableOn D, fun f hf η hη => ?_⟩
  have hv (u : ℂ) : HasFourierSupportInDualCone (ForwardConeFlat 2 n)
      ((innerSL ℂ u).comp (D.comp (test n))) := by
    intro g hg
    have hzero : osiiCanonicalFrequencyDistribution D g = 0 :=
      hs g (fun p hp hr => hg p hp hr.1)
    change ⟪u,osiiCanonicalFrequencyDistribution D g⟫_ℂ = 0
    rw [hzero, inner_zero_right]
  simpa only [smul_eq_mul, mul_comm] using point_limit D hv f hf η hη

theorem eq_of_boundary {F G : Position n → ℂ} {D : Test 2 n → ℂ}
    (hF : UniqueCFT.Tube.Boundary F D) (hG : UniqueCFT.Tube.Boundary G D)
    {z : Position n} (hz : z ∈ forwardTube 2 n) : F z = G z := by
  apply sub_eq_zero.mp
  refine IsingI.eq_zero_of_boundary_compact_zero (hF.holo.sub hG.holo) ?_ z hz
  intro f hf η hη
  have h := (hF.limit f hf η hη).sub (hG.limit f hf η hη)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_sub (IsingI.integrable_approach_compact hF.holo hη hε hf)
    (IsingI.integrable_approach_compact hG.holo hη hε hf)]
  simp only [Pi.sub_apply, sub_mul]

variable {Label : Type*} {J : JointField 2 H Label} {W : JointDistribution 2 Label}

theorem joint_boundary (hs : JointSpectralSupport W) (n : ℕ) (l : Fin n → Label) :
    UniqueCFT.Tube.Boundary (point (W n l)) (W n l) :=
  point_boundary (joint_spectrum hs n l)

theorem joint_limit [CompleteSpace H] (hJ : J.IsRegular) (hW : J.Represents W)
    (hs : JointSpectralSupport W) (l : Fin n → Label)
    (f : Test 2 n) (hf : HasCompactSupport (⇑f)) (η : Config 2 n) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 n, f x • point (distribution hJ hW l) (approach x η ε))
      (𝓝[>] 0) (𝓝 (distribution hJ hW l f)) :=
  point_limit _ (distribution_support hJ hW hs l) f hf η hη

#check @point_limit
#print axioms point_limit
#check @point_boundary
#print axioms point_boundary
#check @eq_of_boundary
#print axioms eq_of_boundary
#check @joint_boundary
#print axioms joint_boundary
#check @joint_limit
#print axioms joint_limit

end StressTensor.IsingIII.OPE.Buffered.Tube
end
