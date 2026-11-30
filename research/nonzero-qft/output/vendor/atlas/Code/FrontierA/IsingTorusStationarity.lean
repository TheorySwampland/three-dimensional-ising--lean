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
public import Code.Foundations.ConfigSpace
public import Code.FrontierA.IsingTorusCharacter
public import Code.FrontierA.IsingTorusDissemination
public import Code.FrontierA.IsingTorusGaussianDomination

@[expose] public section
open Finset
open scoped BigOperators

namespace StatMech.FrontierA

open StatMech.Ising

variable {d k : Nat}


noncomputable def isingTorusTwoPoint (beta : Real)
    (x y : IsingDyadicTorus d k) : Real :=
  (∑ sigma : ConfigSpace (IsingDyadicTorus d k),
      Real.exp (-(beta / 2) *
        isingTorusDirichlet (isingTorusSpinField sigma)) *
      isingTorusSpinField sigma x * isingTorusSpinField sigma y) /
    isingTorusShiftedPartition (d := d) (k := k) beta 0

private theorem isingTorus_weight_translateConfig
    (a : IsingDyadicTorus d k) (beta : Real)
    (sigma : ConfigSpace (IsingDyadicTorus d k)) :
    Real.exp (-(beta / 2) * isingTorusDirichlet
        (isingTorusSpinField (isingTorusTranslateConfig a sigma))) =
      Real.exp (-(beta / 2) *
        isingTorusDirichlet (isingTorusSpinField sigma)) := by
  rw [isingTorusSpinField_translateConfig,
    isingTorusDirichlet_translateField]

private theorem isingTorus_twoPointNumerator_translate
    (a x y : IsingDyadicTorus d k) (beta : Real) :
    (∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        Real.exp (-(beta / 2) *
          isingTorusDirichlet (isingTorusSpinField sigma)) *
        isingTorusSpinField sigma (x + a) *
          isingTorusSpinField sigma (y + a)) =
      ∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        Real.exp (-(beta / 2) *
          isingTorusDirichlet (isingTorusSpinField sigma)) *
        isingTorusSpinField sigma x * isingTorusSpinField sigma y := by
  calc
    (∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        Real.exp (-(beta / 2) *
          isingTorusDirichlet (isingTorusSpinField sigma)) *
        isingTorusSpinField sigma (x + a) *
          isingTorusSpinField sigma (y + a)) =
      ∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        Real.exp (-(beta / 2) * isingTorusDirichlet
          (isingTorusSpinField (isingTorusTranslateConfig a sigma))) *
        isingTorusSpinField (isingTorusTranslateConfig a sigma) x *
          isingTorusSpinField (isingTorusTranslateConfig a sigma) y := by
        apply Finset.sum_congr rfl
        intro sigma _
        rw [isingTorus_weight_translateConfig]
        rfl
    _ = ∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        Real.exp (-(beta / 2) *
          isingTorusDirichlet (isingTorusSpinField sigma)) *
        isingTorusSpinField sigma x * isingTorusSpinField sigma y := by
      exact (isingTorusTranslateConfigEquiv a).sum_comp (fun sigma =>
        Real.exp (-(beta / 2) *
          isingTorusDirichlet (isingTorusSpinField sigma)) *
        isingTorusSpinField sigma x * isingTorusSpinField sigma y)


theorem isingTorusAveragedTwoPoint_eq_twoPoint
    (beta : Real) (z : IsingDyadicTorus d k) :
    isingTorusAveragedTwoPoint beta z = isingTorusTwoPoint beta 0 z := by
  let W : ConfigSpace (IsingDyadicTorus d k) → Real := fun sigma =>
    Real.exp (-(beta / 2) *
      isingTorusDirichlet (isingTorusSpinField sigma))
  let N : IsingDyadicTorus d k → Real := fun x =>
    ∑ sigma : ConfigSpace (IsingDyadicTorus d k),
      W sigma * isingTorusSpinField sigma x *
        isingTorusSpinField sigma (x + z)
  have hN (x : IsingDyadicTorus d k) : N x = N 0 := by
    dsimp [N, W]
    have h := isingTorus_twoPointNumerator_translate x 0 z beta
    simpa [add_comm] using h
  have hsum :
      (∑ sigma : ConfigSpace (IsingDyadicTorus d k),
          W sigma * ∑ x : IsingDyadicTorus d k,
            isingTorusSpinField sigma x *
              isingTorusSpinField sigma (x + z)) =
        Fintype.card (IsingDyadicTorus d k) * N 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc]
    change (∑ x : IsingDyadicTorus d k, N x) = _
    simp_rw [hN]
    simp
  unfold isingTorusAveragedTwoPoint isingTorusTwoPoint
  change
    (∑ sigma : ConfigSpace (IsingDyadicTorus d k),
        W sigma * ∑ x : IsingDyadicTorus d k,
          isingTorusSpinField sigma x *
            isingTorusSpinField sigma (x + z)) /
      (isingTorusShiftedPartition beta 0 *
        Fintype.card (IsingDyadicTorus d k)) = _
  rw [hsum]
  dsimp [N, W]
  have hZ := (isingTorusShiftedPartition_zero_pos
    (d := d) (k := k) beta).ne'
  have hcard : (Fintype.card (IsingDyadicTorus d k) : Real) ≠ 0 := by
    positivity
  field_simp
  ring
end StatMech.FrontierA

end
