module

public import IsingI.Barrier.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variation of the relative pressure

Flipping a single spin shows that a nonzero field cannot have constant
energy. Positivity of the Gibbs weights then gives a strict supporting
plane inequality.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type*} [Fintype V]

@[simp] theorem P_zero (J : V → V → ℝ) : P J 0 = 0 := sub_self _

theorem average_energy (J : V → V → ℝ) (h a : V → ℝ) :
    average J h (fieldEnergy a) = ∑ i, a i * mean J h i := by
  simp only [mean, average, fieldEnergy, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Derivative along an arbitrary signed field direction. -/
theorem hasDerivAt_P (J : V → V → ℝ) (h a : V → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => P J (h + r • a))
      (∑ i, a i * mean J (h + t • a) i) t := by
  have he (σ : V → Bool) : HasDerivAt (fun r : ℝ => mass J (h + r • a) σ)
      (mass J (h + t • a) σ * fieldEnergy a σ) t := by
    unfold mass
    apply HasDerivAt.exp
    simp only [hamiltonian_field_add]
    have hw (i : V) : HasDerivAt (fun r : ℝ => (r • a) i * sgn (σ i))
        (a i * sgn (σ i)) t := by
      exact (((hasDerivAt_id' t).mul_const (a i)).mul_const (sgn (σ i))).congr_deriv
        (by simp)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hw i)).const_add _
  have hz : HasDerivAt (fun r : ℝ => part J (h + r • a))
      (∑ σ, mass J (h + t • a) σ * fieldEnergy a σ) t :=
    HasDerivAt.fun_sum (fun σ _ => he σ)
  rw [← average_energy]
  exact (hz.log (part_pos J _).ne').sub_const _

private theorem exists_energy_ne {a : V → ℝ} (ha : a ≠ 0) (c : ℝ) :
    ∃ σ : V → Bool, fieldEnergy a σ ≠ c := by
  by_contra! h
  apply ha
  funext i
  have ht := h (fun _ => true)
  have hu := h (fun j => decide (j ≠ i))
  have hd : fieldEnergy a (fun _ => true) - fieldEnergy a (fun j => decide (j ≠ i))
      = 2 * a i := by
    unfold fieldEnergy
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [sgn]
      ring
    · intro j _ hj
      simp [sgn, hj]
    · simp
  rw [ht, hu, sub_self] at hd
  exact show a i = 0 by linarith

/-- Strictness follows because a nonzero linear observable cannot be a
constant on the entire spin cube. -/
theorem tangent_lt (J : V → V → ℝ) (h k : V → ℝ) (hne : h ≠ k) :
    P J h + (∑ i, (k i - h i) * mean J h i) < P J k := by
  let d := P J k - P J h
  let r := fun σ => fieldEnergy (k - h) σ - d
  have he : average J h (fun σ => Real.exp (r σ)) = 1 := by
    have hd : Real.exp d = part J k / part J h := by
      dsimp [d, P]
      rw [sub_sub_sub_cancel_right, Real.exp_sub, Real.exp_log (part_pos J k),
        Real.exp_log (part_pos J h)]
    have hm (σ : V → Bool) :
        mass J h σ * Real.exp (r σ) = mass J k σ / Real.exp d := by
      dsimp only [r, fieldEnergy]
      rw [Real.exp_sub, ← mul_div_assoc, ← mass_field_add J h (k - h), add_sub_cancel]
    unfold average
    simp_rw [hm]
    rw [hd]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change part J k / (part J k / part J h) / part J h = _
    have hk := part_pos J k
    have hh := part_pos J h
    field_simp
  have hs : average J h (fun σ => r σ + 1) < average J h (fun σ => Real.exp (r σ)) := by
    apply (div_lt_div_iff_of_pos_right (part_pos J h)).mpr
    apply Finset.sum_lt_sum
    · exact fun σ _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mass_pos J h σ).le
    obtain ⟨σ, hσ⟩ := exists_energy_ne (sub_ne_zero.mpr hne.symm) d
    exact ⟨σ, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (sub_ne_zero.mpr hσ)) (mass_pos J h σ)⟩
  rw [he, average_add, average_const] at hs
  dsimp only [r] at hs
  rw [average_sub, average_const, average_energy] at hs
  simp only [Pi.sub_apply, d] at hs
  linarith

/-- Supporting plane at the field h. -/
theorem tangent (J : V → V → ℝ) (h k : V → ℝ) :
    P J h + (∑ i, (k i - h i) * mean J h i) ≤ P J k := by
  by_cases e : h = k
  · simp [e]
  exact (tangent_lt J h k e).le

theorem P_nonneg (J : V → V → ℝ) (h : V → ℝ) : 0 ≤ P J h := by
  simpa only [P_zero, mean_zero, mul_zero, Finset.sum_const_zero, add_zero] using
    tangent J 0 h

end IsingI.Barrier
