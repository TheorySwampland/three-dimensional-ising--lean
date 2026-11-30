module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Finite ordered products of bounded operators and the real suffix telescope. -/

@[expose] public section
noncomputable section

open Set

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Applying the factors in written order means that the largest index acts first. -/
def orderedApply {n : ℕ} (L : Fin n → H →L[ℂ] H) (v : H) : H :=
  Fin.foldr n (fun j w => L j w) v

@[simp] theorem orderedApply_zero (L : Fin 0 → H →L[ℂ] H) (v : H) :
    orderedApply L v = v := by simp [orderedApply]

theorem orderedApply_succ {n : ℕ} (L : Fin (n + 1) → H →L[ℂ] H) (v : H) :
    orderedApply L v = L 0 (orderedApply (L ∘ Fin.succ) v) := by
  rw [orderedApply, Fin.foldr_succ, orderedApply]
  rfl

/-- The product contains exactly one operator-norm factor for each insertion. -/
theorem norm_orderedApply_le {n : ℕ} (L : Fin n → H →L[ℂ] H) (v : H)
    {R : ℝ} (hR : 0 ≤ R) (hL : ∀ j, ‖L j‖ ≤ R) :
    ‖orderedApply L v‖ ≤ R ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderedApply_succ]
    calc
      _ ≤ ‖L 0‖ * ‖orderedApply (L ∘ Fin.succ) v‖ := (L 0).le_opNorm _
      _ ≤ R * (R ^ n * ‖v‖) := mul_le_mul (hL 0) (ih _ (fun j => hL j.succ)) (norm_nonneg _) hR
      _ = _ := by rw [pow_succ]; ring

/-- A suffix recurrence controls the error by the norm of each bounded prefix.
Only the real reference suffixes are used on the right of a one-step defect. -/
theorem norm_orderedApply_sub_le {n : ℕ} (L : Fin n → H →L[ℂ] H) (v : H)
    (u : Fin (n + 1) → H) (hbase : u (Fin.last n) = v)
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (hL : ∀ j, ‖L j‖ ≤ R)
    (hstep : ∀ j : Fin n, ‖L j (u j.succ) - u j.castSucc‖ ≤ R * ε) :
    ‖orderedApply L v - u 0‖ ≤ (n : ℝ) * R ^ n * ε := by
  induction n with
  | zero =>
    have heq : u 0 = v := hbase
    simp [heq]
  | succ n ih =>
    have hu : ∀ j : Fin n, j.succ.castSucc = j.castSucc.succ := fun _ => rfl
    have hbase' : (u ∘ Fin.succ) (Fin.last n) = v := hbase
    have hstep' (j : Fin n) :
        ‖(L ∘ Fin.succ) j ((u ∘ Fin.succ) j.succ) - (u ∘ Fin.succ) j.castSucc‖ ≤ R * ε := by
      simpa only [Function.comp_apply, hu] using hstep j.succ
    have htail := ih (L ∘ Fin.succ) (u ∘ Fin.succ) hbase' (fun j => hL j.succ) hstep'
    rw [orderedApply_succ]
    have hdiff :
        L 0 (orderedApply (L ∘ Fin.succ) v) - u 0 =
          L 0 (orderedApply (L ∘ Fin.succ) v - u (Fin.succ 0)) +
            (L 0 (u (Fin.succ 0)) - u 0) := by
      rw [map_sub]
      abel
    rw [hdiff]
    have hmajor : R * ε ≤ (R ^ n * R) * ε :=
      mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          (one_le_pow₀ hR (n := n)) (zero_le_one.trans hR))) hε
    calc
      _ ≤ ‖L 0 (orderedApply (L ∘ Fin.succ) v - u (Fin.succ 0))‖ +
          ‖L 0 (u (Fin.succ 0)) - u 0‖ := norm_add_le _ _
      _ ≤ ‖L 0‖ * ‖orderedApply (L ∘ Fin.succ) v - u (Fin.succ 0)‖ + R * ε :=
        add_le_add ((L 0).le_opNorm _) (hstep 0)
      _ ≤ R * ((n : ℝ) * R ^ n * ε) + R * ε :=
        add_le_add (mul_le_mul (hL 0) htail (norm_nonneg _) (zero_le_one.trans hR)) le_rfl
      _ ≤ R * ((n : ℝ) * R ^ n * ε) + (R ^ n * R) * ε := add_le_add le_rfl hmajor
      _ = _ := by rw [pow_succ, Nat.cast_succ]; ring

/-- Holomorphy of a finite operator product follows by bounded operator evaluation. -/
theorem differentiableOn_orderedApply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {U : Set X} {L : Fin n → X → H →L[ℂ] H}
    (hL : ∀ j, DifferentiableOn ℂ (L j) U) (v : H) :
    DifferentiableOn ℂ (fun x => orderedApply (fun j => L j x) v) U := by
  induction n with
  | zero =>
    simpa only [orderedApply_zero] using
      (differentiableOn_const v : DifferentiableOn ℂ (fun _ : X => v) U)
  | succ n ih =>
    simp_rw [orderedApply_succ]
    exact (hL 0).clm_apply (ih (L := L ∘ Fin.succ) (fun j => hL j.succ))

end NonzeroQFT
