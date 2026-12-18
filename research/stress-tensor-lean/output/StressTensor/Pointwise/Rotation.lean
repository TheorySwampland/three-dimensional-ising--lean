module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic projections by a single rotation around the body diagonal.
For each nonzero displacement, each rotated component has a quadratic
numerator whose three coefficients cannot vanish simultaneously. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

namespace Rotation

def a (t : ℝ) := (1 - t ^ 2) / (1 + 3 * t ^ 2)
def b (t : ℝ) := (2 * t ^ 2 - 2 * t) / (1 + 3 * t ^ 2)
def c (t : ℝ) := (2 * t ^ 2 + 2 * t) / (1 + 3 * t ^ 2)

/-- Rational parametrization of a rotation fixing (1,1,1). -/
def turn (t : ℝ) : Tensor :=
  !![a t, b t, c t; c t, a t, b t; b t, c t, a t]

private theorem unit (t : ℝ) :
    a t * a t + b t * b t + c t * c t = 1 := by
  have h : 0 < 1 + 3 * t ^ 2 := by positivity
  unfold a b c
  field_simp
  ring

private theorem orthogonal (t : ℝ) :
    a t * b t + b t * c t + c t * a t = 0 := by
  have h : 0 < 1 + 3 * t ^ 2 := by positivity
  unfold a b c
  field_simp
  ring

theorem turn_orthogonal (t : ℝ) : (turn t).transpose * turn t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    linarith only [unit t, orthogonal t]

private theorem row_nonzero {u v w : ℝ} (h : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a t * u + b t * v + c t * w ≠ 0 := by
  let d := 2 * (w - v)
  let f := 2 * (v + w) - u
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun t => d + t * f) (𝓝[>] 0) (𝓝 d) := by
    simpa using (ht.mul_const f).const_add d
  have hu : Tendsto (fun t => u + t * (d + t * f)) (𝓝[>] 0) (𝓝 u) := by
    simpa using (ht.mul hd).const_add u
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t * (d + t * f) ≠ 0 := by
    by_cases hz : u = 0
    · simp only [hz, zero_add]
      by_cases he : d = 0
      · have hf : f ≠ 0 := by
          intro hn
          unfold d at he
          unfold f at hn
          rcases h with h | h | h <;> apply h <;> linarith
        filter_upwards [hp] with t ht'
        rw [he, zero_add]
        exact mul_ne_zero ht'.ne' (mul_ne_zero ht'.ne' hf)
      filter_upwards [hp, hd.eventually_ne he] with t ht' he'
      exact mul_ne_zero ht'.ne' he'
    exact hu.eventually_ne hz
  filter_upwards [h₀] with t hnum
  have hden : 0 < 1 + 3 * t ^ 2 := by positivity
  have he : a t * u + b t * v + c t * w =
      (u + t * (d + t * f)) / (1 + 3 * t ^ 2) := by
    unfold a b c d f
    field_simp
    ring
  rw [he]
  exact div_ne_zero hnum hden.ne'

theorem component_nonzero {v : Point 2} (hv : v ≠ 0) (d : Fin 3) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (turn t).mulVec v d ≠ 0 := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! he
    apply hv
    ext i
    fin_cases i <;> simp [he]
  fin_cases d
  · simpa [turn, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using row_nonzero h
  · have h' : v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 0 ≠ 0 := by tauto
    simpa [turn, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm]
      using row_nonzero h'
  · have h' : v 2 ≠ 0 ∨ v 0 ≠ 0 ∨ v 1 ≠ 0 := by tauto
    simpa [turn, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm]
      using row_nonzero h'

theorem eventually_distinct {n : ℕ} {x : Config 2 n} (h : Function.Injective x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : Fin 3, Function.Injective (fun j => (turn t).mulVec (x j) d) := by
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (d : Fin 3) (i j : Fin n), i ≠ j →
      (turn t).mulVec (x i - x j) d ≠ 0 := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    exact (component_nonzero (sub_ne_zero.mpr (h.ne hij)) d).mono fun _ hn _ => hn
  filter_upwards [hall] with t ht d i j he
  by_contra hij
  apply ht d i j hij
  rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
  exact he

end Rotation

theorem exists_distinct_rotation {n : ℕ} {x : Config 2 n} (h : Function.Injective x) :
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧
      ∀ d : Fin 3, Function.Injective (fun j => Q.mulVec (x j) d) := by
  obtain ⟨t, ht⟩ := (Rotation.eventually_distinct h).exists
  exact ⟨Rotation.turn t, Rotation.turn_orthogonal t, ht⟩

end StressTensor.Pointwise
end
