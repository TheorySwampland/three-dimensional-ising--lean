module

public import IsingI.OrderedTests
import IsingI.Boundary
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanTubeIdentity

/-! Strictly ordered positive Wick values determine a scalar holomorphic
function on the whole absolute tube, including the empty configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Continuation

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction

#check @forwardTube_eq_of_eq_on_wickRealSection
#check @mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube

theorem eq_of_wick {n : ℕ} {F G : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (he : ∀ Y ∈ orderedPositiveTimeRegion 2 n, F (wickRotate Y) = G (wickRotate Y)) :
    ∀ Z ∈ forwardTube 2 n, F Z = G Z := by
  rw [IsingI.forwardTube_eq] at hF hG ⊢
  exact forwardTube_eq_of_eq_on_wickRealSection F G hF hG fun Y hY =>
    he Y (mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube hY)

#check @StressTensor.IsingIII.RealTime.Continuation.eq_of_wick

#print axioms StressTensor.IsingIII.RealTime.Continuation.eq_of_wick

end StressTensor.IsingIII.RealTime.Continuation
end
