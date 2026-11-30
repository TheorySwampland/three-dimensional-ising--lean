module

public import NonzeroQFT.RegularityCoordinate
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Order.Interval.Finset.Fin

/-! Cut increments as coordinates for configurations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

private def cutIncrementMap {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n) :
    ((Fin d × Fin n) → ℝ) →ₗ[ℝ] (Fin n → Fin d → ℝ) where
  toFun u a i := ∑ k ∈ Finset.Iic (rank i a), u (i, k)
  map_add' u v := by
    funext a i
    exact Finset.sum_add_distrib
  map_smul' t u := by
    funext a i
    change (∑ k ∈ Finset.Iic (rank i a), t • u (i, k)) = t • ∑ k ∈ Finset.Iic (rank i a), u (i, k)
    rw [Finset.smul_sum]

private theorem cutIncrementMap_injective {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n) :
    Function.Injective (cutIncrementMap rank) := by
  intro u v h
  funext p
  obtain ⟨i, k⟩ := p
  refine wellFounded_lt.induction (C := fun j => u (i, j) = v (i, j)) k ?_
  intro k ih
  have hs : (∑ j ∈ Finset.Iic k, u (i, j)) = ∑ j ∈ Finset.Iic k, v (i, j) := by
    simpa [cutIncrementMap] using congrFun (congrFun h ((rank i).symm k)) i
  rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_congr rfl (fun j hj => ih j (Finset.mem_Iio.mp hj))] at hs
  exact add_right_cancel hs

/-- Cumulative cut increments produce the displacement of each configuration coordinate. -/
@[no_expose] def cutIncrementEquiv {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n) :
    ((Fin d × Fin n) → ℝ) ≃L[ℝ] (Fin n → Fin d → ℝ) :=
  ((cutIncrementMap rank).linearEquivOfInjective (cutIncrementMap_injective rank) (by
    simp [Module.finrank_pi_fintype, Nat.mul_comm])).toContinuousLinearEquiv

theorem cutIncrementEquiv_apply {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n)
    (u : (Fin d × Fin n) → ℝ) (a : Fin n) (i : Fin d) :
    cutIncrementEquiv rank u a i = ∑ k ∈ Finset.Iic (rank i a), u (i, k) := by
  unfold cutIncrementEquiv
  rfl

theorem norm_cutIncrementEquiv_le {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n)
    (u : (Fin d × Fin n) → ℝ) : ‖cutIncrementEquiv rank u‖ ≤ (n : ℝ) * ‖u‖ := by
  have hbound : 0 ≤ (n : ℝ) * ‖u‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hbound).2
  intro a
  apply (pi_norm_le_iff_of_nonneg hbound).2
  intro i
  rw [cutIncrementEquiv_apply]
  calc
    ‖∑ k ∈ Finset.Iic (rank i a), u (i, k)‖ ≤
        ∑ k ∈ Finset.Iic (rank i a), ‖u (i, k)‖ := norm_sum_le ..
    _ ≤ ∑ _k ∈ Finset.Iic (rank i a), ‖u‖ :=
      Finset.sum_le_sum fun k _ => norm_le_pi_norm u (i, k)
    _ ≤ (n : ℝ) * ‖u‖ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      have hcard : (Finset.Iic (rank i a)).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.Iic (rank i a))
      exact_mod_cast hcard

theorem configurationSuffixShift_eq_add {n d : ℕ} (rank : Fin n ≃ Fin n) (i : Fin d)
    (k : ℕ) (t : ℝ) (z : Fin n → Fin d → ℝ) :
    configurationSuffixShift rank i k t z =
      fun a => z a + if k ≤ (rank a).val then t • Pi.single i (1 : ℝ) else 0 := by
  funext a j
  by_cases hj : j = i <;> by_cases hk : k ≤ (rank a).val <;>
    simp [configurationSuffixShift, hj, hk]

private theorem cutIncrementEquiv_single {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n)
    (i : Fin d) (k : Fin n) (t : ℝ) (a : Fin n) (j : Fin d) :
    cutIncrementEquiv rank (t • Pi.single (i, k) (1 : ℝ)) a j =
      if j = i ∧ k.val ≤ (rank i a).val then t else 0 := by
  rw [cutIncrementEquiv_apply]
  by_cases hj : j = i
  · subst j
    simp [Pi.single_apply, Finset.sum_ite_eq']
  · simp [hj]

theorem cutIncrementEquiv_add_single {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n)
    (u : (Fin d × Fin n) → ℝ) (i : Fin d) (k : Fin n) (t : ℝ) :
    cutIncrementEquiv rank (u + t • Pi.single (i, k) (1 : ℝ)) =
      configurationSuffixShift (rank i) i k.val t (cutIncrementEquiv rank u) := by
  rw [map_add]
  funext a j
  rw [Pi.add_apply, Pi.add_apply, cutIncrementEquiv_single]
  by_cases h : j = i ∧ k ≤ rank i a <;> simp [configurationSuffixShift, h]

/-- In a translated cut chart, replacing a zero cut increment translates precisely its suffix. -/
theorem cutIncrementEquiv_update {n d : ℕ} (rank : Fin d → Fin n ≃ Fin n)
    (x : Fin n → Fin d → ℝ) (p : Fin d × Fin n) (u : (Fin d × Fin n) → ℝ) (t : ℝ) :
    x + cutIncrementEquiv rank (Function.update u p t) =
      configurationSuffixShift (rank p.1) p.1 p.2.val t
        (x + cutIncrementEquiv rank (Function.update u p 0)) := by
  have hu : Function.update u p t = Function.update u p 0 + t • Pi.single p (1 : ℝ) := by
    funext q
    by_cases hq : q = p <;> simp [hq]
  obtain ⟨i, k⟩ := p
  rw [hu, cutIncrementEquiv_add_single, configurationSuffixShift_eq_add,
    configurationSuffixShift_eq_add]
  funext a
  simp only [Pi.add_apply, add_assoc]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
