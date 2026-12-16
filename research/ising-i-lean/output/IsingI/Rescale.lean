module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import PositiveFourth.UnitMoment
import Solution

/-!
# Rescaling a reconstructed field

A positive field multiplier acts on an order-n moment by its n-th power.
The reflected form is the old form on the rescaled Borchers sequence.
The Wick partner of these new data is identified by uniqueness.
-/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (IsWickPair from_schwinger_to_wightman_uniqueness_and_growth)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Filter

private theorem flatOrZero_smul {d n : ℕ} (f : Test d n) {z : ℂ} (hz : z ≠ 0) :
    flatOrZero (z • f) = z • flatOrZero f := by
  have hiff : VanishesOnDiagonal (z • f) ↔ VanishesOnDiagonal f :=
    (QFTInfra.OsterwalderSchraderAxiom.zeroDiagonalSubmodule d n).smul_mem_iff hz
  have hpos (g : Test d n) (h : VanishesOnDiagonal g) :
      flatOrZero g = (⟨g, h⟩ : ZeroTest d n) := by
    unfold flatOrZero
    exact dite_eq_left h
  have hneg (g : Test d n) (h : ¬VanishesOnDiagonal g) : flatOrZero g = 0 := by
    unfold flatOrZero
    exact dite_eq_right h
  by_cases h : VanishesOnDiagonal f
  · rw [hpos _ (hiff.mpr h), hpos _ h]
    rfl
  · rw [hneg _ (mt hiff.mp h), hneg _ h, smul_zero]

section Euclidean
variable {d : ℕ} [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz)

/-- Multiplying the n-th component of a Borchers sequence by cⁿ
multiplies each reflected product of degrees n and m by cⁿ⁺ᵐ. -/
theorem reflection_positive_scale {c : ℝ} (hc : 0 < c) :
    E2.InteriorPositiveTime (fun n f => (c : ℂ) ^ n * E.S n f) := by
  intro F hF H hH
  let G : Borchers d := {
    funcs := fun n => (c : ℂ) ^ n • F.funcs n
    bound := F.bound
    bound_spec := fun n hn => by rw [F.bound_spec n hn, smul_zero] }
  have hG (n : ℕ) :
      tsupport (G.funcs n : Config d n → ℂ) ⊆ orderedPositiveTimeRegion d n :=
    (tsupport_smul_subset_right (fun _ => (c : ℂ) ^ n) (F.funcs n)).trans (hF n)
  let K := fun n m => (c : ℂ) ^ (n + m) • H n m
  have hK (n m : ℕ) : OSTensorRelation (G.funcs n) (G.funcs m) (K n m) := by
    intro x
    simp only [G, K, smul_apply, smul_eq_mul, hH n m x, map_mul, map_pow,
      Complex.conj_ofReal, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  have hform : osInnerProduct E.S G G (fun n m => flatOrZero (K n m)) =
      osInnerProduct (fun n f => (c : ℂ) ^ n * E.S n f) F F
        (fun n m => flatOrZero (H n m)) := by
    unfold osInnerProduct
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    dsimp only [K]
    rw [flatOrZero_smul _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne')),
      (E.E0_linear _).map_smul, smul_eq_mul]
  rw [← hform]
  exact E.E2_reflection_positive G hG K hK

/-- The common field scale preserves each OS axiom, with the
clustering tolerance divided by the scale of the product. -/
def scaleOS {c : ℝ} (hc : 0 < c) : OS d E2.InteriorPositiveTime E4.Schwartz where
  S n f := (c : ℂ) ^ n * E.S n f
  E0_tempered n := continuous_const.mul (E.E0_tempered n)
  E0_linear n := by
    constructor
    · intro f g
      rw [(E.E0_linear n).map_add, mul_add]
    · intro z f
      rw [(E.E0_linear n).map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  E0_reality n f g hfg := by
    rw [map_mul, map_pow, Complex.conj_ofReal, E.E0_reality n f g hfg]
  E1_translation_invariant n a f g hfg := by
    rw [E.E1_translation_invariant n a f g hfg]
  E1_rotation_invariant n R hR hd f g hfg := by
    rw [E.E1_rotation_invariant n R hR hd f g hfg]
  E2_reflection_positive := reflection_positive_scale E hc
  E3_symmetric n σ f g hfg := by
    rw [E.E3_symmetric n σ f g hfg]
  E4_cluster n m f g ε hε := by
    have hp := pow_pos hc (n + m)
    obtain ⟨r, hr, h⟩ := E.E4_cluster n m f g _ (div_pos hε hp)
    refine ⟨r, hr, ?_⟩
    intro a ha hlarge t ht u hu
    rw [mul_mul_mul_comm ((c : ℂ) ^ n) _ ((c : ℂ) ^ m), ← pow_add, ← mul_sub,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_comm]
    exact (lt_div_iff₀ hp).mp (h a ha hlarge t ht u hu)

/-- The exponential factor is bounded by one extra factorial, so the
derivative-order slope in the OS II growth estimate stays fixed. -/
theorem originalGrowth_scale {c : ℝ} (hc : 0 < c) (hg : OriginalGrowth E.S) :
    OriginalGrowth (scaleOS E hc).S := by
  obtain ⟨hnorm, s, A, γ, hs, hA, hbound⟩ := hg
  refine ⟨?_, s, Real.exp c * A, 1 + γ, hs, mul_pos (Real.exp_pos c) hA, ?_⟩
  · intro f
    change (c : ℂ) ^ 0 * E.S 0 f = _
    rw [pow_zero, one_mul, hnorm]
  intro n hn f
  have hfact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hpow : c ^ n ≤ Real.exp c * (n.factorial : ℝ) :=
    (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp c hc.le n)
  change ‖(c : ℂ) ^ n * E.S n f‖ ≤ _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Real.rpow_add hfact, Real.rpow_one]
  exact (mul_le_mul hpow (hbound n hn f) (norm_nonneg _)
    (mul_pos (Real.exp_pos _) hfact).le).trans_eq (by ac_rfl)

end Euclidean

/-- Rescale the full joint distributions and their Schwinger restrictions
using the same multiplier as the pushforward of the field law. -/
theorem schwinger_scale {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E) {c : ℝ} (hc : 0 < c) :
    IsSchwingerFamilyOf (μ.map (fun ω => c • ω)) (scaleOS E hc) := by
  obtain ⟨M, hm, he, hs, hg⟩ := hr
  refine ⟨fun n => (c : ℂ) ^ n • M n, ?_, ?_, ?_, originalGrowth_scale E hc hg⟩
  · intro n f
    obtain ⟨hi, t, ht, hmt⟩ := hm n f
    refine ⟨ConstructiveQFT.Model.Ising3D.ScalingLimit.integrable_prod_fieldLaw_smul c hi,
      t, ht, ?_⟩
    change (c : ℂ) ^ n * M n t = _
    have hscale : mixedMoment (μ.map (fun ω => c • ω)) f = c ^ n * mixedMoment μ f :=
      ConstructiveQFT.Model.Ising3D.ScalingLimit.mixedMoment_fieldLaw_smul μ c f
    rw [hmt, hscale, Complex.ofReal_mul, Complex.ofReal_pow]
  · intro n Q v hQ f g hfg
    exact congrArg ((c : ℂ) ^ n * ·) (he n Q v hQ f g hfg)
  · intro n f
    exact congrArg ((c : ℂ) ^ n * ·) (hs n f)

/-- The same holomorphic kernel, multiplied by cⁿ in order n, has
the corresponding scaled boundary and Euclidean pairing. -/
theorem wickPair_scale {d : ℕ} {S : SchwingerFamily d} {W : NPointFamily d}
    (hw : IsWickPair S W) (c : ℝ) :
    IsWickPair (fun n f => (c : ℂ) ^ n * S n f) (fun n f => (c : ℂ) ^ n * W n f) := by
  intro n
  obtain ⟨F, hF, hb, hs⟩ := hw n
  refine ⟨fun z => (c : ℂ) ^ n * F z, hF.const_mul _, ?_, ?_⟩
  · intro f η hη
    simp only [mul_assoc, integral_const_mul]
    exact (hb f η hη).const_mul _
  · intro f
    simp only [hs, mul_assoc, integral_const_mul]

/-- A positive change of field units preserves reconstruction. The new
Wightman distributions are uniquely determined in every degree. -/
theorem reconstruction_scale {μ : FieldLaw} {R : WightmanFamily 2}
    (h : IsWightmanReconstruction μ R) {c : ℝ} (hc : 0 < c) :
    ∃ T : WightmanFamily 2, IsWightmanReconstruction (μ.map (fun ω => c • ω)) T ∧
      ∀ n f, T.W n f = (c : ℂ) ^ n * R.W n f := by
  obtain ⟨hp, E, hr, hw, _, _, h₁, h₂⟩ := h
  have hr' := schwinger_scale hr hc
  obtain ⟨T, hT, hg, hu⟩ :=
    from_schwinger_to_wightman_uniqueness_and_growth (scaleOS E hc)
      (originalGrowth_scale E hc (by obtain ⟨_, _, _, _, hg⟩ := hr; exact hg))
  have heq : T.W = fun n f => (c : ℂ) ^ n * R.W n f :=
    (hu _ (wickPair_scale hw c)).symm
  have hp' : HasPositiveReflectedPairing (μ.map (fun ω => c • ω)) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.HasPositiveReflectedPairing.smul hp hc
  refine ⟨T, ⟨hp', scaleOS E hc, hr', hT, hg, hu, ?_, ?_⟩, ?_⟩
  · funext f
    simp only [heq, h₁, Pi.zero_apply, mul_zero]
  · intro hz
    apply h₂
    funext f
    have hzf := congrFun hz f
    rw [heq] at hzf
    exact (mul_eq_zero.mp hzf).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne'))
  · intro n f
    rw [heq]

end IsingI
end
