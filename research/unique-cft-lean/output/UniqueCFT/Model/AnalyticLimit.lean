module

public import UniqueCFT.Model.PlaneRigidity
public import UniqueCFT.Model.Report.Spatial.ActualBalance
public import UniqueCFT.Model.Report.Spatial.ActualRelative
public import UniqueCFT.Selection.ChartMild

/-!
# The full lattice limit from finite-dimensional analytic motion

The Ward ascent, its reduction to the original pairing, and every
lattice or field input to the endpoint comparison are supplied here.
The geometric statement concerns nonnegative analytic functions on
Euclidean spaces, with a single radius for every polygon length.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D Rigidity

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem unique_cft_of_analytic_motion (ν : CriticalState) (h : Chain.AnalyticMotion) :
    HasUniqueCFTLimit ν := by
  apply unique_cft_of_arc_balance ν
  · intro p P n w a D V C x L hu _ _ _ _ mesh R hμ hcf hL hr _
    exact L.arc_balance hμ hcf hL hr hu
  intro E _ _ _ T x M ht B hb
  exact M.control_of_mild hb h ht

end UniqueCFT
end
