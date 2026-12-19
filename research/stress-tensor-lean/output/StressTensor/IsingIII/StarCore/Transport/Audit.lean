module

import StressTensor.IsingIII.StarCore.Transport.Main

open StressTensor.IsingIII.StarCore

#check @HasPairCore
#check @pair_mem
#check @UniqueCFT.Geometry.Wedge.conjugate_commutant
#check @UniqueCFT.Geometry.Wedge.mem_conjugate
#check @VonNeumannAlgebra.mem_commutant_iff
#check @LinearIsometryEquiv.symm_conjStarAlgEquiv_apply_apply
#check @LinearIsometryEquiv.inner_map_map
#check @Submodule.topologicalClosure_minimal
#check @ContinuousLinearEquiv.restrictScalars
#check @ContinuousLinearEquiv.prodCongr

#check @pairClosure_pullback
#print axioms pairClosure_pullback
#check @HasPairCore.pullback
#print axioms HasPairCore.pullback
