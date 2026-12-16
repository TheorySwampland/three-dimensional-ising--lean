module

public import UniqueCFT.Lattice.Fusion.GhostField
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hyperbolic observables for a pair of magnetic probes. The identities
use only sign symmetry and hold for arbitrary real fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion.Sign

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (h k : V → ℝ)

def source (h : V → ℝ) (σ : V → Bool) := ∑ i, h i * sgn (σ i)

private theorem mass_add (σ : V → Bool) :
    mass J 0 σ * Real.exp (source h σ) = mass J h σ := by
  simpa only [zero_add, source] using (mass_field_add J 0 h σ).symm

private theorem mass_sub (σ : V → Bool) :
    mass J 0 σ * Real.exp (-source h σ) = mass J (-h) σ := by
  simpa only [source, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using mass_add J (-h) σ

theorem average_cosh :
    average J 0 (fun σ => Real.cosh (source h σ)) = part J h / part J 0 := by
  rw [average]
  simp only [Real.cosh_eq, ← mul_div_assoc, mul_add, mass_add, mass_sub,
    ← Finset.sum_div, Finset.sum_add_distrib]
  change ((part J h + part J (-h)) / 2) / part J 0 = _
  rw [part_neg, add_self_div_two]

theorem average_spin_sinh (x : V) :
    average J 0 (fun σ => sgn (σ x) * Real.sinh (source h σ)) =
      mean J h x * part J h / part J 0 := by
  have he (σ : V → Bool) :
      mass J 0 σ * (sgn (σ x) * Real.sinh (source h σ)) =
      (mass J h σ * sgn (σ x) - mass J (-h) σ * sgn (σ x)) / 2 := by
    rw [Real.sinh_eq, ← mass_add J h σ, ← mass_sub J h σ]
    ring
  rw [average]
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [← average_mul_part, ← average_mul_part]
  change (mean J h x * part J h - mean J (-h) x * part J (-h)) / 2 / _ = _
  rw [mean_neg, part_neg]
  ring

theorem average_magnetization (x : V) :
    mean J h x =
      average J 0 (fun σ => sgn (σ x) * Real.sinh (source h σ)) /
        average J 0 (fun σ => Real.cosh (source h σ)) := by
  rw [average_spin_sinh, average_cosh, div_div_div_cancel_right₀ (part_pos J 0).ne',
    mul_div_cancel_right₀ _ (part_pos J h).ne']

theorem average_interaction :
    (part J (h+k) - part J (h-k)) / (part J (h+k) + part J (h-k)) =
      average J 0 (fun σ => Real.sinh (source h σ) * Real.sinh (source k σ)) /
      average J 0 (fun σ => Real.cosh (source h σ) * Real.cosh (source k σ)) := by
  have hplus (σ : V → Bool) : source (h+k) σ = source h σ + source k σ := by
    simp only [source, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hminus (σ : V → Bool) : source (h-k) σ = source h σ - source k σ := by
    simp only [source, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hp := average_cosh J (h+k)
  have hm := average_cosh J (h-k)
  simp only [hplus, Real.cosh_add, average_add] at hp
  simp only [hminus, Real.cosh_sub, average_sub] at hm
  let a := average J 0 (fun σ => Real.cosh (source h σ) * Real.cosh (source k σ))
  let b := average J 0 (fun σ => Real.sinh (source h σ) * Real.sinh (source k σ))
  change a + b = _ at hp
  change a - b = _ at hm
  change _ = b / a
  rw [eq_div_iff (part_pos J 0).ne'] at hp hm
  rw [← hp, ← hm, show (a+b) * part J 0 - (a-b) * part J 0 = b * (2 * part J 0) by ring,
    show (a+b) * part J 0 + (a-b) * part J 0 = a * (2 * part J 0) by ring,
    mul_div_mul_right _ _ (mul_pos (by norm_num) (part_pos J 0)).ne']

end UniqueCFT.Fusion.Sign
end
