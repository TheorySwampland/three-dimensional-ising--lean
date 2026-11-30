module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Local adaptation of the pinned Atlas statistical-mechanics development.
Only declarations required for the finite torus covariance and Green bound are included. -/


public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Real RealInnerProductSpace

namespace StatMech.FrontierA

abbrev IsingMomentumSpace (d : Nat) := EuclideanSpace Real (Fin d)
end StatMech.FrontierA

end
