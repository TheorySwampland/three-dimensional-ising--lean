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
public import Code.FrontierA.IsingDyadicGreenGrid
public import Code.FrontierA.IsingTorusGaussianDomination
public import Code.Lattice.HypercubicLattice

@[expose] public section
open Bornology Filter Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate Pointwise Topology

namespace StatMech.FrontierA

variable {d : Nat}

open Lattice

def isingSiteToDyadicTorus (k : Nat) (x : Site d) :
    IsingDyadicTorus d k :=
  fun i => (x i : ZMod (isingDyadicSide k))

theorem isingDyadicTorus_card (d k : Nat) :
    Fintype.card (IsingDyadicTorus d k) = isingDyadicSide k ^ d := by
  simp [IsingDyadicTorus, isingDyadicSide, Fintype.card_fun]


end StatMech.FrontierA
end
