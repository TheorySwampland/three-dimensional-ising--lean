module

import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Main
import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Test

/-! Signatures and axiom dependencies of the physical chart and its windows. -/

open StressTensor.IsingIII.RadialSpin.Intrinsic

#check @inversion
#print axioms inversion
#check @inversion_self
#print axioms inversion_self
#check @inversion_preserving
#print axioms inversion_preserving
#check @inversion_reads
#print axioms inversion_reads
#check @physicalSample_preserving
#print axioms physicalSample_preserving
#check @toPhysicalWith
#print axioms toPhysicalWith
#check @toPhysicalWith_identification
#print axioms toPhysicalWith_identification
#check @toPhysical
#print axioms toPhysical
#check @toPhysical_identification
#print axioms toPhysical_identification
#check @toPhysical_ae
#print axioms toPhysical_ae
#check @toPhysical_vacuum
#print axioms toPhysical_vacuum
#check @toPhysical_embed
#print axioms toPhysical_embed
#check @toPhysical_project
#print axioms toPhysical_project
#check @toPhysical_project_embed
#print axioms toPhysical_project_embed
#check @kMoved
#print axioms kMoved
#check @kMoved_good
#print axioms kMoved_good
#check @kTest
#print axioms kTest
#check @kTest_apply
#print axioms kTest_apply
#check @kTest_k
#print axioms kTest_k
#check @kTest_support
#print axioms kTest_support
#check @kSample_test
#print axioms kSample_test
