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
public import Code.FrontierA.IsingInfraredReduction
public import Code.FrontierA.IsingTorusCharacter
public import Code.FrontierA.IsingTorusGaussianDomination

@[expose] public section
open Finset
open scoped BigOperators ComplexConjugate

namespace StatMech.FrontierA

variable {Gamma : Type*} [Fintype Gamma] [AddCommGroup Gamma]

private theorem addChar_apply_mul_conj_apply
    (chi : AddChar Gamma Complex) (x y : Gamma) :
    chi y * conj (chi x) = chi (y - x) := by
  rw [← AddChar.inv_apply_eq_conj, AddChar.map_sub_eq_div]
  rfl


theorem finiteTorusFourierCoeff_sum_mul_conj
    (G : Gamma → Real) (x : Gamma) :
    (∑ chi : AddChar Gamma Complex,
        finiteTorusFourierCoeff G chi * conj (chi x)) =
      Fintype.card Gamma * G x := by
  classical
  unfold finiteTorusFourierCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ y : Gamma, ∑ chi : AddChar Gamma Complex,
        ((G y : Complex) * chi y) * conj (chi x)) =
        ∑ y : Gamma, (G y : Complex) *
          ∑ chi : AddChar Gamma Complex, chi (y - x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _
      rw [mul_assoc, addChar_apply_mul_conj_apply]
    _ = ∑ y : Gamma, (G y : Complex) *
          (if y = x then Fintype.card Gamma else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [AddChar.sum_apply_eq_ite]
      simp only [sub_eq_zero]
      split_ifs <;> simp
    _ = Fintype.card Gamma * G x := by
      simp
      ring


theorem finiteTorus_fourier_inversion
    (G : Gamma → Real) (x : Gamma) :
    (G x : Complex) =
      (1 / Fintype.card Gamma : Complex) *
        ∑ chi : AddChar Gamma Complex,
          finiteTorusFourierCoeff G chi * conj (chi x) := by
  rw [finiteTorusFourierCoeff_sum_mul_conj]
  have hcard : (Fintype.card Gamma : Complex) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp


private theorem isingTorus_eq_sum_val_nsmul_step
    {d k : Nat} (x : IsingDyadicTorus d k) :
    x = ∑ i : Fin d, (x i).val • isingTorusStep i := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  calc
    x j = ((x j).val : ZMod (2 ^ (k + 2))) :=
      (ZMod.natCast_zmod_val (x j)).symm
    _ = ∑ i : Fin d, (x i).val • isingTorusStep i j := by
      rw [Finset.sum_eq_single j]
      · simp [isingTorusStep]
      · intro i _ hij
        simp [isingTorusStep, hij]
      · simp


theorem isingTorusCharacterDispersion_pos_of_ne_zero
    {d k : Nat} (chi : AddChar (IsingDyadicTorus d k) Complex)
    (hchi : chi ≠ 0) :
    0 < isingTorusCharacterDispersion chi := by
  have hexists : ∃ i : Fin d, chi (isingTorusStep i) ≠ 1 := by
    by_contra hnone
    push_neg at hnone
    apply hchi
    ext x
    rw [isingTorus_eq_sum_val_nsmul_step x]
    change chi (∑ i : Fin d, (x i).val • isingTorusStep i) = 1
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        rw [Finset.sum_insert his, AddChar.map_add_eq_mul, ih,
          AddChar.map_nsmul_eq_pow, hnone, one_pow, one_mul]
  obtain ⟨i, hi⟩ := hexists
  have hterm : 0 < Complex.normSq (1 - chi (isingTorusStep i)) := by
    rw [Complex.normSq_pos]
    exact sub_ne_zero.mpr hi.symm
  unfold isingTorusCharacterDispersion
  have hle := Finset.single_le_sum
    (fun j _ => Complex.normSq_nonneg (1 - chi (isingTorusStep j)))
    (Finset.mem_univ i)
  exact hterm.trans_le hle
end StatMech.FrontierA

end
