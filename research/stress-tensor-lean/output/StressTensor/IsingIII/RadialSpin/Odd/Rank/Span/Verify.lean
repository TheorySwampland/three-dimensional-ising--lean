module

import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Generator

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
