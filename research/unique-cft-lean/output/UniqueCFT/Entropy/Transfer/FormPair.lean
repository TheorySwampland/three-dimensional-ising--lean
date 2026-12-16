module

public import UniqueCFT.Entropy.Transfer.ShellForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matrix entries on the two copies and on the plane
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Matrix
open scoped Matrix.Norms.L2Operator

variable {U M Z : Type*} [Fintype U] [Fintype M] [Fintype Z]
    (B : Matrix U U ℝ) {a : M → Z → U → ℝ} {p : M → U → ℝ}

theorem matrixPair_shell [Nonempty U] (ha : ∀ m z u, 0 < a m z u) (f g : Z → ℝ) :
    matrixPair B (shellVector a (fun _ _ => f)) (shellVector a (fun _ _ => g)) =
      ∑ m, ∑ z, ∑ t, ∑ u, a m z u * a m t u *
        (f z * insertion B (a m z) (a m t) * g t) := by
  have he (f : Z → ℝ) (m : M) :
      shellVector a (fun _ _ => f) m = ∑ z, f z • a m z := by
    funext u
    simp only [shellVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [he, he, mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hd : 0 < a m z ⬝ᵥ a m t :=
    Finset.sum_pos (fun u _ => mul_pos (ha _ _ _) (ha _ _ _)) Finset.univ_nonempty
  rw [← Finset.sum_mul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  change f z * (g t * _) = (a m z ⬝ᵥ a m t) * _
  rw [insertion]
  field_simp

theorem matrixPair_plane [DecidableEq U] (hp : ∀ m u, 0 < p m u) (f g : U → M → ℝ) :
    matrixPair B (planeVector p f) (planeVector p g) =
      ∑ m, ∑ u, p m u * (f u m *
        vacuumAction (B * diagonal (fun i => g i m)) (p m) u) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : diagonal (fun i => g i m) *ᵥ (fun i => Real.sqrt (p m i)) = planeVector p g m := by
    funext i
    rw [mulVec_diagonal, planeVector, mul_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [vacuumAction, ← mulVec_mulVec, he]
  have hs := Real.sqrt_pos.mpr (hp m u)
  have hsq := Real.sq_sqrt (hp m u).le
  change Real.sqrt (p m u) * f u m * _ = _
  field_simp
  rw [hsq]
  ring

end UniqueCFT.Entropy.Transfer
end
