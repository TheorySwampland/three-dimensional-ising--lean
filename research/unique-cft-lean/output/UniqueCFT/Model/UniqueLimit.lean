module

public import UniqueCFT.Model.AngularEndpoint
public import UniqueCFT.Model.Report.Spatial.Hereditary
public import UniqueCFT.Model.Report.Spatial.ActualRelative
public import UniqueCFT.Lattice.Report.Spatial.CubeAction
public import UniqueCFT.Selection.ChartFinal

/-!
# The unique three-dimensional critical Ising field

Select the invariant interior normalization before extracting an
angular table. The equality states admit a common physical chart.
Its actual Ward pairing and the primitive on its finite center
control the endpoints of every nonempty subfamily.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Selection Rigidity Report Report.Spatial

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem unique_cft_limit (ν : CriticalState) : HasUniqueCFTLimit ν := by
  obtain ⟨p,r,hr,hp,hD⟩ := Cube.action.exists_test
  obtain ⟨s,hf,Q,_,he⟩ := plane_endpoint ν p
  apply s.hereditary_cft Q hf _ he
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  apply Report.Radial.cube_hereditary hD hr hp hs equalitySet_subset_clusterSet
  intro P n w a D V C x _ L hu
  obtain ⟨B,hB⟩ := L.relative hu
  exact L.germ.weak_control hB L.analytic

end UniqueCFT
end
