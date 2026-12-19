module

import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Main

open StressTensor.IsingIII.RadialSpin.Odd.Rank

set_option pp.proofs true

#check @componentSpan
#check @componentSpan_finite
#check @component
#check @component_induction
#check @component_ext
#check @span_generator

#print axioms componentSpan
#print axioms componentSpan_finite
#print axioms component
#print axioms component_induction
#print axioms component_ext
#print axioms span_generator

#check @Acts.casimir_eq
#check @span_casimir
#check @span_even
#check @span_mode

#print axioms Acts.casimir_eq
#print axioms span_casimir
#print axioms span_even
#print axioms span_mode

#check @span_angular
#check @rank_zero

#print axioms span_angular
#print axioms rank_zero
