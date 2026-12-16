module

public import UniqueCFT.Lattice.Report.Arc.Separation.Rows
public import NonzeroQFT.AtlasUpperCubeGeometry

/-! The anchored separation scale for the connected two-point reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def spatial : Scale Site where
  extent i := 1+(latticeRadius i:ℝ)
  gap i := 1+(latticeRadius i:ℝ)
  wide _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  apart _ := le_add_of_nonneg_right (Nat.cast_nonneg _)

end UniqueCFT.Report.Arc.Separation
end
