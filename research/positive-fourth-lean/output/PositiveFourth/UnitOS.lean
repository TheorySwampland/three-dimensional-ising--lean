module

public import ConstructiveQFT.OsterwalderSchraderAxiom.LinearGrowth
import Mathlib.Analysis.Complex.Exponential

/-! Positive field units for the scalar Osterwalder–Schrader axioms. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.OsterwalderSchraderAxiom

variable {d : ℕ} [NeZero d]

/-- A field multiplier acts on each Schwinger distribution in its own degree.
In the reflection form this is equivalent to multiplying each component of
the Borchers test by the corresponding power. -/
def OsterwalderSchraderFamily.rescaleField (S : OsterwalderSchraderFamily d)
    (c : ℝ) (hc : 0 < c) : OsterwalderSchraderFamily d where
  S n f := (c : ℂ) ^ n * S.S n f
  normalized f := by rw [pow_zero, one_mul, S.normalized]
  E0_tempered n := continuous_const.mul (S.E0_tempered n)
  E0_linear n := by
    constructor
    · intro f g
      rw [(S.E0_linear n).map_add, mul_add]
    · intro z f
      rw [(S.E0_linear n).map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  E0_reality n f g hfg := by
    rw [map_mul, map_pow, Complex.conj_ofReal, S.E0_reality n f g hfg]
  E1_translation_invariant n a f g hfg := by
    rw [S.E1_translation_invariant n a f g hfg]
  E1_rotation_invariant n R hR hd f g hfg := by
    rw [S.E1_rotation_invariant n R hR hd f g hfg]
  E2_reflection_positive F hF := by
    let G : Borchers d := {
      funcs := fun n => (c : ℂ) ^ n • F.funcs n
      bound := F.bound
      bound_spec := fun n hn => by rw [F.bound_spec n hn, smul_zero] }
    have hG (n) : IsPositiveTimeTest (G.funcs n) := by
      intro k x hx
      change iteratedFDeriv ℝ k ((c : ℂ) ^ n • (F.funcs n : Config d n → ℂ)) x = 0
      rw [iteratedFDeriv_const_smul_apply ((F.funcs n).smooth _).contDiffAt,
        hF n k x hx, smul_zero]
    obtain ⟨H, hH, _⟩ := S.E2_reflection_positive F hF
    obtain ⟨K, hK, hpos⟩ := S.E2_reflection_positive G hG
    have htensor (n m) : K n m = (c : ℂ) ^ (n + m) • H n m := by
      apply Subtype.ext
      apply SchwartzMap.ext
      intro x
      change (K n m).val x = (c : ℂ) ^ (n + m) * (H n m).val x
      rw [hK n m x, hH n m x]
      simp only [G, smul_apply, smul_eq_mul, map_mul, map_pow,
        Complex.conj_ofReal, pow_add]
      exact mul_mul_mul_comm _ _ _ _
    have hform : osInnerProduct S.S G G K =
        osInnerProduct (fun n f => (c : ℂ) ^ n * S.S n f) F F H := by
      unfold osInnerProduct
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [htensor, (S.E0_linear _).map_smul, smul_eq_mul]
    exact ⟨H, hH, by rw [← hform]; exact hpos⟩
  E3_symmetric n σ f g hfg := by
    rw [S.E3_symmetric n σ f g hfg]
  E4_cluster n m f g hf hg ε hε := by
    have hp := pow_pos hc (n + m)
    obtain ⟨R, hR, hcluster⟩ := S.E4_cluster n m f g hf hg _ (div_pos hε hp)
    refine ⟨R, hR, fun a ha hlarge => ?_⟩
    obtain ⟨t, ht, hsmall⟩ := hcluster a ha hlarge
    refine ⟨t, ht, ?_⟩
    rw [mul_mul_mul_comm ((c : ℂ) ^ n) _ ((c : ℂ) ^ m), ← pow_add, ← mul_sub,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_comm]
    exact (lt_div_iff₀ hp).mp hsmall

/-- The OS II bound absorbs the extra exponential factor into one more
factorial. The derivative order stays unchanged. -/
theorem OsterwalderSchraderFamily.linearGrowth_rescaleField (S : OsterwalderSchraderFamily d)
    (c : ℝ) (hc : 0 < c) (h : LinearGrowth S.S) :
    LinearGrowth (S.rescaleField c hc).S := by
  obtain ⟨s, A, γ, hs, hA, hbound⟩ := h
  refine ⟨s, Real.exp c * A, 1 + γ, hs, mul_pos (Real.exp_pos c) hA, ?_⟩
  intro n hn f
  have hfact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hpow : c ^ n ≤ Real.exp c * (n.factorial : ℝ) :=
    (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp c hc.le n)
  change ‖(c : ℂ) ^ n * S.S n f‖ ≤ _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Real.rpow_add hfact, Real.rpow_one]
  exact (mul_le_mul hpow (hbound n hn f) (norm_nonneg _)
    (mul_pos (Real.exp_pos _) hfact).le).trans_eq (by ac_rfl)

end ConstructiveQFT.OsterwalderSchraderAxiom
end
