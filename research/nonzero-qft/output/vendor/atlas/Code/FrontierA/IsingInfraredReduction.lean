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
open Finset Filter Set Topology
open scoped BigOperators ComplexConjugate

namespace StatMech.FrontierA

variable {Gamma : Type*} [Fintype Gamma] [AddCommGroup Gamma]


noncomputable def finiteTorusFourierCoeff
    (G : Gamma → ℝ) (chi : AddChar Gamma ℂ) : ℂ :=
  ∑ z : Gamma, (G z : ℂ) * chi z
end StatMech.FrontierA


end
