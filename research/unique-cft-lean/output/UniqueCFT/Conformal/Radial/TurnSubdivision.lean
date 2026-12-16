module

public import UniqueCFT.Conformal.Radial.TurnPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passing from the tangent parameter for two small balls to an
angle estimate, followed by a subdivision into equal small angles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {hμ : IsSubsequentialScalingLimit ν p m μ}
    {hs : IsScaleCovariant μ Δ} {u : Space μ} {i j : Fin 3}

private theorem small_tangent {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/200) :
    0 < tan a ∧ tan a ≤ 1/100 ∧ 7*tan a ≤ 71/10*a := by
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two ha (by linarith only [hb,Real.pi_gt_three])
  have hc : 99/100 ≤ cos a := by
    have h := pow_le_pow_left₀ ha.le hb 2
    linarith only [h,Real.one_sub_sq_div_two_le_cos (x := a)]
  have hu : tan a ≤ 101/100*a + a/1000 := by
    rw [Real.tan_eq_sin_div_cos,div_le_iff₀ (by linarith only [hc])]
    apply (Real.sin_le ha.le).trans
    nlinarith only [ha,mul_le_mul_of_nonneg_left hc ha.le]
  exact ⟨ht,by linarith only [hb,hu],by linarith only [ha,hu]⟩

theorem turn_multiple (hij : i ≠ j) (u : Space μ) (a : ℝ) (n : ℕ) :
    ‖turn hμ i j (n*a) u - u‖ ≤ n * ‖turn hμ i j a u - u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,turn_add hμ hij,add_mul,one_mul,
      add_comm ((n:ℝ) * _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (turn hμ i j (n*a) u) _).trans
      (add_le_add ?_ ih)
    rw [← map_sub,(turn hμ i j (n*a)).norm_map]

theorem TurnBound.of_tangent (hij : i ≠ j)
    (h : ∀ u, Primary hμ hs d u → ∀ a : ℝ, 0 < tan a → tan a ≤ 1/100 →
      ‖turn hμ i j a u - u‖ ≤ (7 * tan a) * ‖u‖) : TurnBound hμ hs d i j := by
  intro u hu a ha
  rcases ha.eq_or_lt with he|hp
  · simp [← he]
  obtain ⟨n,hn⟩ := exists_nat_gt (200*a)
  have hn' : 0 < (n:ℝ) := by linarith only [hp,hn]
  have hs' : a/n ≤ 1/200 := (div_le_iff₀ hn').mpr (by linarith only [hn])
  obtain ⟨ht,ht',ht''⟩ := small_tangent (div_pos hp hn') hs'
  have hb := (h u hu _ ht ht').trans (mul_le_mul_of_nonneg_right ht'' (norm_nonneg _))
  have hm := (turn_multiple (hμ := hμ) hij u (a/n) n).trans
    (mul_le_mul_of_nonneg_left hb hn'.le)
  rw [mul_div_cancel₀ a hn'.ne'] at hm
  exact hm.trans_eq (by field_simp)

end UniqueCFT.Radial
end
