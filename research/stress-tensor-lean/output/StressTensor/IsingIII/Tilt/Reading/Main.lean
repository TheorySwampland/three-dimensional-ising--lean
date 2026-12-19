module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
import IsingI.OrderedTests

/-! On the strictly ordered positive Wick slice, a continuation of the
joint distribution agrees with its spectral tube representative. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel orderedTube)

#check @IsContinuation.ordered
#check @DifferentiableOn.mono
#check @UniqueCFT.Tube.Boundary.mk
#check @OPE.Buffered.Tube.eq_of_boundary
#check @OPE.Buffered.Tube.joint_boundary
#check @IsingI.wickRotate_mem_forwardTube

theorem strict_reading {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ}
    (hs : JointSpectralSupport W) (hK : IsContinuation W K)
    {n : ℕ} (l : Fin n → Λ) {X : Config 2 n}
    (hp : ∀ i, 0 < X i 0) (hm : StrictMono fun i => X i 0) :
    K n l X = OPE.Buffered.Tube.point (W n l) (wickRotate X) := by
  obtain ⟨F, hF, hb, he⟩ := hK.ordered n l
  have hsub : forwardTube 2 n ⊆ orderedTube n := by
    intro z hz i hi
    have hg : ((fun a => (z ⟨i.val + 1, hi⟩ a).im) - (fun a => (z i a).im) : Point 2) ∈
        openFutureCone 2 := hz ⟨i.val + 1, hi⟩
    simp only [Complex.sub_im]
    exact hg
  have hB : UniqueCFT.Tube.Boundary F (W n l) :=
    ⟨hF.mono hsub, fun f _ => hb f⟩
  have hx : wickRotate X ∈ forwardTube 2 n :=
    IsingI.wickRotate_mem_forwardTube fun i => ⟨hp i, fun _ hij => hm hij⟩
  exact (he X hm).trans (OPE.Buffered.Tube.eq_of_boundary hB
    (OPE.Buffered.Tube.joint_boundary hs n l) hx)

#check @strict_reading
#print axioms strict_reading

end StressTensor.IsingIII.Tilt
