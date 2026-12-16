module

public import UniqueCFT.Conformal.Domain.Heat

/-! Estimate the high-frequency part of a finite sum of heat regularizations.
The bounded test operator can be a cutoff for an unrelated modular flow.
It is deliberately kept on the left of the heat operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {h : ℝ} {x : E} {f : ℝ → ℝ}
variable (L : E →L[ℝ] E) {B : ℝ}

/-- Testing a time average against a bounded operator preserves a uniform
estimate on the translated vectors over the support of the window. -/
theorem norm_test_window (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : ∀ s ∈ tsupport f, ‖L (U.U (h * s) x)‖ ≤ B) :
    ‖L (window U f h x)‖ ≤ (∫ s : ℝ, |f s|) * B := by
  rw [window, ← L.integral_comp_comm (integrable_window U hf hc h x), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (L.integrable_comp (integrable_window U hf hc h x)).norm
    ((hf.integrable_of_hasCompactSupport hc).abs.mul_const B)
  intro s
  change ‖L (f s • U.U (h * s) x)‖ ≤ |f s| * B
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  by_cases hs : s ∈ tsupport f
  · exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hs]

namespace Heat

variable (S : Heat U) {t : ℝ}

private theorem norm_test_heat_difference (ht : 0 ≤ t) (j k : ℕ)
    (hb : ∀ m : ℕ, k ≤ m → m ≤ k + j → ‖L (S.T (m * t) x)‖ ≤ B) :
    ‖L (S.T (k * t) (S.difference t j x))‖ ≤ 2^j * B := by
  induction j generalizing k with
  | zero => simpa using hb k le_rfl le_rfl
  | succ j ih =>
    have ha := ih k (fun m hm hm' => hb m hm (by omega))
    have hb' := ih (k + 1) (fun m hm hm' => hb m (by omega) (by omega))
    have hu : S.T (k * t) (S.T t (S.difference t j x)) =
        S.T (((k + 1 : ℕ) : ℝ) * t) (S.difference t j x) := by
      rw [← S.add _ _ (by positivity) ht, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [difference_succ, map_sub, hu, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add ha hb').trans_eq (by rw [pow_succ]; ring))

/-- Recover the original test from its j positive-time samples, paying
the norm of one high-order heat difference and a finite binomial cost. -/
theorem norm_test_le (ht : 0 ≤ t) (j : ℕ)
    (hb : ∀ k : ℕ, 0 < k → k ≤ j → ‖L (S.T (k * t) x)‖ ≤ B) :
    ‖L x‖ ≤ (2^j - 1) * B + ‖L (S.difference t j x)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ha := ih (fun k hk hk' => hb k hk (by omega))
    have hh := S.norm_test_heat_difference L ht j 1
      (fun m hm hm' => hb m hm (by omega))
    rw [Nat.cast_one, one_mul] at hh
    rw [difference_succ, map_sub, pow_succ]
    linarith only [ha, hh,
      norm_sub_norm_le (L (S.difference t j x)) (L (S.T t (S.difference t j x)))]

end Heat
end UniqueCFT.Diamond.Domain
end
