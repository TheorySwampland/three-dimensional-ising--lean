module

public import UniqueCFT.Conformal.Radial.ShellEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! If the coordinates up to a prescribed exponent vanish, the shell
projection decays by that power. Only the corresponding weighted sum of
local L² norms occurs on the right-hand side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Δ : ℝ} (hcf : IsConformalField μ Δ)
    {N : ℕ} {f : ℕ → Ambient μ} {r : ℕ → ℝ} {d R : ℝ}

theorem weight_summable (hr : ∀ i, 1 ≤ r i)
    (ha : Summable (fun i => r i ^ N * ‖f i‖)) (hd : d ≤ (N : ℝ)) :
    Summable (fun i => r i ^ d * ‖f i‖) := by
  refine ha.of_norm_bounded fun i => ?_
  have hi := Real.rpow_nonneg (zero_le_one.trans (hr i)) d
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hi (norm_nonneg _)),← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hr i) hd) (norm_nonneg _)

theorem base_summable (hr : ∀ i, 1 ≤ r i)
    (ha : Summable (fun i => r i ^ N * ‖f i‖)) : Summable f :=
  ha.of_norm_bounded fun i => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hr i))

include hμ in
theorem zero_sum (hr : ∀ i, 1 ≤ r i) (hf : ∀ i, f i ∈ localSpace μ (inside (r i)))
    (ha : Summable (fun i => r i ^ N * ‖f i‖)) (hd : 0 ≤ d) (hb : d ≤ (N : ℝ))
    (hz : HasCoordinate hcf.1 d (∑' i, f i) 0) :
    HasSum (fun i => coordinate hcf.1 d (r i) (f i)) 0 := by
  have hs := weight_summable hr ha hb
  have he := (coordinate_series hμ hcf hd hr hf hs).unique hz
  have hm : Summable (fun i => coordinate hcf.1 d (r i) (f i)) :=
    hs.of_norm_bounded fun i => coordinate_le hcf.1 d (zero_lt_one.trans_le (hr i)) _
  exact he ▸ hm.hasSum

include hμ in
theorem shell_sum (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℕ → Ambient μ} {r : ℕ → ℝ},
      (∀ i, 1 ≤ r i) → (∀ i, f i ∈ localSpace μ (inside (r i))) →
      Summable (fun i => r i ^ N * ‖f i‖) →
      (∀ d : ℝ, 0 ≤ d → d ≤ (N:ℝ) → HasCoordinate hcf.1 d (∑' i, f i) 0) →
      ∀ R : ℝ, 0 < R → ‖shell hcf.1 R (∑' i, f i)‖ ≤
        (B*(R^N)⁻¹) * (∑' i, r i^N * ‖f i‖) := by
  obtain ⟨s,hs,he⟩ := shell_estimate hμ hcf N
  refine ⟨(1+s.card : ℝ),by positivity,fun {f} {r} hr hf ha hz R hR => ?_⟩
  have hl (d : ℝ) (hd : d ∈ s) :
      HasSum (fun i => (R^d)⁻¹ • coordinate hcf.1 d (r i) (f i)) 0 := by
    have h := zero_sum hμ hcf hr hf ha (hs d hd).1 (hs d hd).2
      (hz d (hs d hd).1 (hs d hd).2)
    simpa only [smul_zero] using h.const_smul ((R^d)⁻¹)
  have h := ((shell hcf.1 R).hasSum (base_summable hr ha).hasSum).sub
    (hasSum_sum (f := fun d i => (R^d)⁻¹ • coordinate hcf.1 d (r i) (f i))
      (a := fun _ => 0) hl)
  rw [Finset.sum_const_zero,sub_zero] at h
  exact h.norm_le_of_bounded (ha.hasSum.mul_left ((1+s.card : ℝ)*(R^N)⁻¹))
    fun i => he R (r i) hR (zero_lt_one.trans_le (hr i)) _ (hf i)

theorem shell_tail (hR : 0 < R) (hr : ∀ i, 1 ≤ r i)
    (ha : Summable (fun i => r i ^ N * ‖f i‖)) {k : ℕ}
    (hk : ∀ i, k ≤ i → R ≤ r i) :
    ‖∑' i, f (i+k)‖ ≤ (R^N)⁻¹ * (∑' i, r i^N * ‖f i‖) := by
  let g := fun i => r i ^ N * ‖f i‖
  have hs : Summable (fun i => g (i+k)) := (summable_nat_add_iff k).mpr ha
  have ht : Summable (fun i => f (i+k)) :=
    (summable_nat_add_iff k).mpr (base_summable hr ha)
  have hb : (∑' i, g (i+k)) ≤ ∑' i, g i := by
    have hh : Summable g := ha
    rw [← hh.sum_add_tsum_nat_add k]
    refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (hr i)) _) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (R^N)⁻¹))
  refine ht.hasSum.norm_le_of_bounded (hs.hasSum.mul_left ((R^N)⁻¹)) fun i => ?_
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (hk _ (Nat.le_add_left k i)) _)
    (norm_nonneg _)

end UniqueCFT.Radial
end
