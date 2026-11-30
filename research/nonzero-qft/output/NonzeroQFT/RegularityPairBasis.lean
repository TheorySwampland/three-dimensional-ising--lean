module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! Common and relative increments for two labelled points. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

private def pairIncrementMap (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2) (chooseRight : Fin 3 → Bool) :
    ((Fin 3 ⊕ Fin 3) → ℝ) →ₗ[ℝ] Config 2 2 :=
  let common : ((Fin 3 ⊕ Fin 3) → ℝ) →ₗ[ℝ] Point 2 :=
    LinearMap.pi fun i => LinearMap.proj (.inl i)
  let left : ((Fin 3 ⊕ Fin 3) → ℝ) →ₗ[ℝ] Point 2 :=
    LinearMap.pi fun i => if chooseRight i then 0 else LinearMap.proj (.inr i)
  let right : ((Fin 3 ⊕ Fin 3) → ℝ) →ₗ[ℝ] Point 2 :=
    LinearMap.pi fun i => if chooseRight i then LinearMap.proj (.inr i) else 0
  LinearMap.pi fun a : Fin 2 =>
    if a = 0 then common - E.toLinearEquiv.toLinearMap.comp left
    else common + E.toLinearEquiv.toLinearMap.comp right

private theorem pairIncrementMap_apply_zero (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementMap E chooseRight u 0 =
      (fun i => u (.inl i)) - E (fun i => if chooseRight i then 0 else u (.inr i)) := by
  simp [pairIncrementMap]
  congr 2
  funext i
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem pairIncrementMap_apply_one (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementMap E chooseRight u 1 =
      (fun i => u (.inl i)) + E (fun i => if chooseRight i then u (.inr i) else 0) := by
  simp [pairIncrementMap]
  congr 2
  funext i
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem pairIncrementMap_difference (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementMap E chooseRight u 1 - pairIncrementMap E chooseRight u 0 =
      E (fun i => u (.inr i)) := by
  rw [pairIncrementMap_apply_zero, pairIncrementMap_apply_one]
  calc
    _ = E (fun i => if chooseRight i then u (.inr i) else 0) +
        E (fun i => if chooseRight i then 0 else u (.inr i)) := by abel
    _ = _ := by
      rw [← map_add]
      congr 1
      funext i
      by_cases hi : chooseRight i <;> simp [hi]

private theorem pairIncrementMap_injective (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) : Function.Injective (pairIncrementMap E chooseRight) := by
  intro u v h
  have hright : (fun i => u (.inr i)) = (fun i => v (.inr i)) := E.injective (by
    rw [← pairIncrementMap_difference E chooseRight, ← pairIncrementMap_difference E chooseRight, h])
  have hmasked : (fun i => if chooseRight i then 0 else u (.inr i)) =
      (fun i => if chooseRight i then 0 else v (.inr i)) := by
    funext i
    rw [show u (.inr i) = v (.inr i) from congrFun hright i]
  have hzero := congrFun h (0 : Fin 2)
  rw [pairIncrementMap_apply_zero, pairIncrementMap_apply_zero, hmasked] at hzero
  have hleft := sub_left_inj.mp hzero
  funext p
  cases p with
  | inl i => exact congrFun hleft i
  | inr i => exact congrFun hright i

/-- The left coefficients translate both points, and the right coefficients give their relative
displacement in the basis `E`. Each right coefficient acts on its prescribed label. -/
@[no_expose] def pairIncrementEquiv (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) : ((Fin 3 ⊕ Fin 3) → ℝ) ≃L[ℝ] Config 2 2 :=
  ((pairIncrementMap E chooseRight).linearEquivOfInjective
    (pairIncrementMap_injective E chooseRight) (by
      simp [Config, Point, Module.finrank_pi_fintype])).toContinuousLinearEquiv

theorem pairIncrementEquiv_apply_zero (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementEquiv E chooseRight u 0 =
      (fun i => u (.inl i)) - E (fun i => if chooseRight i then 0 else u (.inr i)) := by
  exact pairIncrementMap_apply_zero E chooseRight u

theorem pairIncrementEquiv_apply_one (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementEquiv E chooseRight u 1 =
      (fun i => u (.inl i)) + E (fun i => if chooseRight i then u (.inr i) else 0) := by
  exact pairIncrementMap_apply_one E chooseRight u

theorem pairIncrementEquiv_difference (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (u : (Fin 3 ⊕ Fin 3) → ℝ) :
    pairIncrementEquiv E chooseRight u 1 - pairIncrementEquiv E chooseRight u 0 =
      E (fun i => u (.inr i)) := by
  exact pairIncrementMap_difference E chooseRight u

theorem pairIncrementEquiv_single_inl (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (i : Fin 3) (a : Fin 2) :
    pairIncrementEquiv E chooseRight (Pi.single (Sum.inl i) (1 : ℝ)) a =
      Pi.single i (1 : ℝ) := by
  have hc : (fun j : Fin 3 =>
      Pi.single (M := fun _ => ℝ) (Sum.inl i : Fin 3 ⊕ Fin 3) 1 (.inl j)) =
      Pi.single i (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  revert a
  rw [Fin.forall_fin_two, pairIncrementEquiv_apply_zero, pairIncrementEquiv_apply_one, hc]
  simp
  rfl

theorem pairIncrementEquiv_single_inr_zero (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (i : Fin 3) :
    pairIncrementEquiv E chooseRight (Pi.single (Sum.inr i) (1 : ℝ)) 0 =
      if chooseRight i then 0 else -E (Pi.single i (1 : ℝ)) := by
  rw [pairIncrementEquiv_apply_zero]
  have hc : (fun j : Fin 3 =>
      Pi.single (M := fun _ => ℝ) (Sum.inr i : Fin 3 ⊕ Fin 3) 1 (.inl j)) = 0 := by
    funext j
    simp
  rw [hc, zero_sub]
  have hr : (fun j : Fin 3 =>
      if chooseRight j then 0 else
        Pi.single (M := fun _ => ℝ) (Sum.inr i : Fin 3 ⊕ Fin 3) 1 (.inr j)) =
      if chooseRight i then 0 else Pi.single i (1 : ℝ) := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases hi : chooseRight i <;> simp [hi]
    · by_cases hi : chooseRight i <;> simp [h, hi]
  rw [hr]
  split_ifs <;> simp

theorem pairIncrementEquiv_single_inr_one (E : (Fin 3 → ℝ) ≃L[ℝ] Point 2)
    (chooseRight : Fin 3 → Bool) (i : Fin 3) :
    pairIncrementEquiv E chooseRight (Pi.single (Sum.inr i) (1 : ℝ)) 1 =
      if chooseRight i then E (Pi.single i (1 : ℝ)) else 0 := by
  rw [pairIncrementEquiv_apply_one]
  have hc : (fun j : Fin 3 =>
      Pi.single (M := fun _ => ℝ) (Sum.inr i : Fin 3 ⊕ Fin 3) 1 (.inl j)) = 0 := by
    funext j
    simp
  rw [hc, zero_add]
  have hr : (fun j : Fin 3 =>
      if chooseRight j then
        Pi.single (M := fun _ => ℝ) (Sum.inr i : Fin 3 ⊕ Fin 3) 1 (.inr j) else 0) =
      if chooseRight i then Pi.single i (1 : ℝ) else 0 := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases hi : chooseRight i <;> simp [hi]
    · by_cases hi : chooseRight i <;> simp [h, hi]
  rw [hr]
  split_ifs <;> simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
