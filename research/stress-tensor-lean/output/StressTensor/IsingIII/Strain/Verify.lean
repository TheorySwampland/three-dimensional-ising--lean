module

import StressTensor.IsingIII.Strain.Basic
import StressTensor.IsingIII.Strain.Window
import StressTensor.IsingIII.Strain.Rigidity
import StressTensor.IsingIII.Strain.Cone
import StressTensor.IsingIII.Strain.Geometry

open StressTensor.IsingIII.Strain

#check @StressTensor.IsingIII.Strain.slope
#check @rate
#check @transport_window_unit
#print axioms transport_window_unit
#check @window_direction
#print axioms window_direction
#check @windows_disjoint
#print axioms windows_disjoint
#check @transport_disjoint
#print axioms transport_disjoint

#check @exists_slope
#print axioms exists_slope
#check @exists_cone
#print axioms exists_cone
#check @exists_region
#print axioms exists_region
#check @Region.centers
#print axioms Region.centers
#check @Region.on_windows
#print axioms Region.on_windows
#check @Region.eventually_disjoint
#print axioms Region.eventually_disjoint
