module

import StressTensor.IsingIII.Strain.Basic
import StressTensor.IsingIII.Strain.Window
import StressTensor.IsingIII.Strain.Rigidity
import StressTensor.IsingIII.Strain.Cone
import StressTensor.IsingIII.Strain.Geometry
import StressTensor.IsingIII.Strain.Kernel
import StressTensor.IsingIII.Strain.Integral
import StressTensor.IsingIII.Strain.Main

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

#check @action_eq_rate
#print axioms action_eq_rate
#check @kernel_pos
#print axioms kernel_pos
#check @moment_pos
#print axioms moment_pos
#check @response_lower
#print axioms response_lower
#check @Region.window_response
#print axioms Region.window_response
#check @Region.normalized_response
#print axioms Region.normalized_response
#check @exists_windows
#print axioms exists_windows
