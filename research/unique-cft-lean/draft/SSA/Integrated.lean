import UniqueCFT.Entropy.Pinned.Loss
import UniqueCFT.Entropy.Mutual.ProductReference
import UniqueCFT.Lattice.Mutual.Ising
import UniqueCFT.Lattice.Pinned.Disk
import UniqueCFT.Lattice.Pinned.Strip
import UniqueCFT.Lattice.PlaneRectangle

open UniqueCFT UniqueCFT.Entropy QFTModel.Ising3D

theorem box_measurements (n : ℕ) :
    Partition.Law (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) :=
  Pinned.law (planeBoxLaw n) (planeBox n)

theorem critical_strip_estimates (ν : CriticalState) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ Sweep.BufferedExterior (planeEntropy ν) C d₀ ∧
      Sweep.SeparatedStrips (planeEntropy ν) C d₀ := by
  obtain ⟨C, d₀, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact ⟨C, d₀, hC, hd, planeBufferedExterior ν hC.le hd h, planeSeparatedStrips ν hd h⟩

#print axioms box_measurements
#print axioms critical_strip_estimates
#print axioms planeDiskExterior
#print axioms Mutual.tendsto_info_of_close
#print axioms planeJoint_productBound
#print axioms strong_subadditivity
