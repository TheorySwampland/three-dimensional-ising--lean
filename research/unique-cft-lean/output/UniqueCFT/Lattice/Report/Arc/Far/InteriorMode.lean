module

public import UniqueCFT.Analysis.Rigidity.Ward.SlotDiscard
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorSlot
public import UniqueCFT.Lattice.Report.Profile.Channel
public import UniqueCFT.Analysis.Rigidity.Arc.Banach
import Mathlib.Tactic.Ring

/-! Inverting the incoming degree-three transfer gives precisely
the nilpotent perturbation required by the interior recurrence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Filter Real
open Rigidity.Profile (Grid Point Gap Scheme site cell site_refine cell_refine)
open scoped Topology TensorProduct

variable {A E : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Module A E] [IsScalarTower ℝ A E] {b : Null.Base A}

theorem scale_nilpotent {n : ℕ} (C : E ≃ₗ[A] E)
    (hc : b.Small 1 (C.toLinearMap -
      algebraMap ℝ A (exp (-log n*3)) • LinearMap.id)) :
    ((C.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap -
      exp (3*log n) • 1)^b.order = 0 := by
  let U := (C.restrictScalars ℝ).toContinuousLinearEquiv
  have h := Profile.marker_power_zero (B := b) (C := C.toLinearMap) (T := U) (fun _ => rfl) hc
  have hi := inverse_power_zero (Y := U.symm.toContinuousLinearMap)
    (exp_pos _) h (ContinuousLinearMap.ext U.apply_symm_apply)
      (ContinuousLinearMap.ext U.symm_apply_apply)
  rw [← exp_neg,show -(-log n*3) = 3*log n by ring] at hi
  exact hi

variable {ι : Type*} {m : ℕ}

theorem on_grid (hb : 2 ≤ m) (k : ℕ) (z : Grid ι) :
    ∀ᶠ n in atTop, site m n (cell m n (site m k z)) = site m k z := by
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [cell_refine hb,site_refine hb]

theorem power_apply (T : E →ₗ[ℝ] E) (k : ℕ) (x : E) :
    (T.toContinuousLinearMap^k) x = (T^k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,ih]
    rfl

end UniqueCFT.Report.Arc.Far
end
