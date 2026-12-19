module

public import StressTensor.IsingIII.Collision.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Odd multilinear powers cancel at opposite relative directions.
After dividing by t, one midpoint derivative remains in every slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Expansion

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {t : ℝ}

/-- The coefficient of a term containing k midpoint directions. -/
def coeff (k : ℕ) (t : ℝ) : ℝ := (t ^ k - (-t) ^ k) / t

theorem piecewise_scale (L : Space [×m]→L[ℝ] ℝ) (u v : Fin m → Space) (s : Finset (Fin m))
    (t : ℝ) : L (s.piecewise (t • u) v) = t ^ s.card * L (s.piecewise u v) := by
  have he := L.toMultilinearMap.map_piecewise_smul (fun _ => t) (s.piecewise u v) s
  have h : s.piecewise (fun i => t • s.piecewise u v i) (s.piecewise u v) =
      s.piecewise (t • u) v := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [h] at he
  simpa only [RingHom.id_apply, Finset.prod_const, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
    using he

theorem full_scale (L : Space [×m]→L[ℝ] ℝ) (t : ℝ) (u : Fin m → Space) :
    L (fun i => t • u i) = t ^ m * L u := by
  simpa only [Fin.prod_const, smul_eq_mul] using L.map_smul_univ (fun _ => t) u

/-- Odd parity changes the sum with opposite relative directions into a
symmetric difference in the midpoint parameter. -/
theorem odd_pair (hm : Odd m) (ht : 0 < t) (L : Space [×m]→L[ℝ] ℝ) (u v : Fin m → Space) :
    (L (fun i => t • u i + v i) + L (fun i => t • u i - v i)) / t =
      2 * ∑ i, L (Function.update v i (u i)) +
      ∑ s : Finset (Fin m) with 2 ≤ s.card, coeff s.card t * L (s.piecewise u v) := by
  have hp : (fun i => t • u i + v i) = v + t • u := by ext1; simp [add_comm]
  have hn : (fun i => t • u i - v i) = fun i => (-1 : ℝ) • (v + (-t) • u) i := by
    ext1
    simp [sub_eq_add_neg, add_comm]
  rw [hp, hn, full_scale, hm.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
  have he := L.toMultilinearMap.map_add_sub_map_add_sub_linearDeriv v (t • u) ((-t) • u)
  rw [← sub_smul, map_smul, MultilinearMap.linearDeriv_apply] at he
  simp only [ContinuousMultilinearMap.coe_coe, smul_eq_mul, piecewise_scale, ← sub_mul] at he
  rw [sub_eq_iff_eq_add.mp he, add_div, Finset.sum_div]
  have hterm (s : Finset (Fin m)) :
      (t ^ s.card - (-t) ^ s.card) * L (s.piecewise u v) / t =
        coeff s.card t * L (s.piecewise u v) := by rw [coeff, div_mul_eq_mul_div]
  simp only [hterm]
  field_simp
  ring

end StressTensor.IsingIII.Collision.Expansion
end
