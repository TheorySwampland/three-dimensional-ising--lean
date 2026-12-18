module

public import StressTensor.Affine.Translation.Split
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Balance the low-mode score, high-mode tail, and change of conditional
density on a growing box. The Laplace exponent for the tail is allowed
to be larger than the exponent used in the low-mode cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter Translation

namespace Rate

variable {C J M K H s t e θ θ₀ B x : ℝ}

theorem low (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hB : 1 ≤ B) (hBH : B ≤ Real.exp (H/4)) :
    lowCost s K H B ≤ 1288 * K^2 * H^2 / s := by
  have htail : Real.exp (-(H/4)) * (1+B+B+2) ≤ 5 := by
    have h := Real.exp_pos (-(H/4))
    have h' : Real.exp (-(H/4)) * B ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hBH h.le).trans_eq ?_
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith only [h', mul_le_mul_of_nonneg_left hB h.le]
  have hcost : 4*H^2 * 1 + 128 * Real.exp (-(H/4)) * (1+B+B+2) ≤ 644 * H^2 := by
    linarith only [htail, one_le_pow₀ hH (n := 2)]
  have hs' := zero_lt_one.trans_le hs
  calc
    _ = 2 * s * (K^2 / s^2) *
        (4*H^2 * 1 + 128 * Real.exp (-(H/4)) * (1+B+B+2)) := by
        unfold lowCost endpointCost
        ring
    _ ≤ 2 * s * (K^2 / s^2) * (644 * H^2) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by field_simp; ring

theorem tail (hH : 40 ≤ H) (hB : B ≤ Real.exp (H/4)) (ht : H^2 ≤ t) :
    Real.exp (-(t/8)) * B ≤ H⁻¹ ^ 4 := by
  have hH' : 0 < H := by linarith only [hH]
  have ht' : -(t/8) + H/4 ≤ -H + -H + (-H + -H) := by
    linarith only [ht, mul_le_mul_of_nonneg_right hH hH'.le, hH']
  have he : Real.exp (-H) ≤ H⁻¹ := by
    rw [Real.exp_neg]
    exact one_div_le_one_div_of_le hH' (by linarith only [Real.add_one_le_exp H])
      |>.trans_eq (one_div H)
      |>.trans' (one_div (Real.exp H)).symm.le
  refine (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr ht').trans ?_
  rw [Real.exp_add, Real.exp_add, ← sq, ← sq, ← pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _

def coeff (J : ℝ) := order * Real.exp order + (3+J)

theorem excess (hJ : 0 < J) (hH : 40 ≤ H) (hB : 1 ≤ B)
    (hBH : B ≤ Real.exp (H/4)) (ht : H^2 ≤ t * H⁻¹ ^ 4) :
    excessCost (H⁻¹ ^ 4) t B J ≤ coeff J * H⁻¹ ^ 4 := by
  have h := tail hH hBH ht
  have h' := mul_le_mul_of_nonneg_left
    (show B+B+(B+J) ≤ B*(3+J) by linarith only [mul_le_mul_of_nonneg_right hB hJ.le])
    (Real.exp_pos (-(t * H⁻¹ ^ 4/8))).le
  unfold excessCost coeff
  linarith only [h', mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3+J)]

theorem chi (he : 0 < e) (he' : e ≤ 1) (hC : 0 ≤ C) (hx : x ≤ C * e^4) :
    e⁻¹ * chiCost (e^2) x x ≤ (21*C+17) * e := by
  have hx' : x ≤ C := hx.trans (mul_le_of_le_one_right hC (pow_le_one₀ he.le he'))
  unfold chiCost
  field_simp
  linarith only [hx, mul_le_mul_of_nonneg_right hx' (pow_nonneg he.le 4)]

theorem volume (hs : 1 ≤ s) (hM : 1 ≤ M) (hm : M ≤ s^(θ/12)) :
    M^6 ≤ s^(θ/2) := by
  refine (pow_le_pow_left₀ (zero_le_one.trans hM) hm 6).trans_eq ?_
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hs)]
  push_cast
  ring_nf

theorem low_power (hs : 1 ≤ s) (hK : 0 ≤ K) (hk : K ≤ C * s^((1:ℝ)/1000))
    (hθ : θ < 1/20) :
    1288 * K^2 * (s^θ)^2 / s ≤ 1288 * C^2 * s^(-θ/2) := by
  have hs' := zero_lt_one.trans_le hs
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hk 2) (by norm_num : (0:ℝ) ≤ 1288))
    (sq_nonneg (s^θ))) hs'.le).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hs'.le, ← Real.rpow_mul_natCast hs'.le,
    ← mul_assoc, mul_assoc (1288*C^2), ← Real.rpow_add hs', mul_div_assoc,
    ← Real.rpow_one s, Real.rpow_one s]
  have hp : ∀ a : ℝ, s^a / s = s^(a-1) := fun a => by rw [Real.rpow_sub hs', Real.rpow_one]
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hs
  push_cast
  linarith only [hθ]

theorem chi_power (hs : 1 ≤ s) (hθ : 0 < θ) (hθ₀ : θ ≤ θ₀)
    (hJ : 0 < J) (hH : 40 ≤ s^θ) (hB : 1 ≤ B) (hBH : B ≤ Real.exp (s^θ/4)) :
    let X := excessCost (s^(-4*θ)) (s^(20*θ₀)) B J
    (s^(-θ))⁻¹ * chiCost ((s^(-θ))^2) X X ≤ (21 * coeff J + 17) * s^(-θ/2) := by
  have hs' := zero_lt_one.trans_le hs
  have ht : (s^θ)^2 ≤ s^(20*θ₀) * (s^θ)⁻¹ ^ 4 := by
    rw [← Real.rpow_neg hs'.le, ← Real.rpow_mul_natCast hs'.le,
      ← Real.rpow_mul_natCast hs'.le, ← Real.rpow_add hs']
    apply Real.rpow_le_rpow_of_exponent_le hs
    push_cast
    linarith only [hθ₀, hθ]
  have hδ : s^(-4*θ) = (s^θ)⁻¹ ^ 4 := by
    rw [← Real.rpow_neg hs'.le, ← Real.rpow_mul_natCast hs'.le]
    push_cast
    ring_nf
  have he : (s^θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hs hθ.le)
  have hc : 0 ≤ coeff J := by
    have ho := order_one
    unfold coeff
    positivity
  dsimp only
  rw [Real.rpow_neg hs'.le, hδ]
  refine (chi (by positivity) he hc (excess hJ hH hB hBH ht)).trans ?_
  rw [← Real.rpow_neg hs'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs
    (by linarith only [hθ])) (by positivity)

end Rate

/-- A single choice of the two cutoffs gives a power gain for both
conditional laws, with room for a polynomially growing observation box. -/
theorem score_rate {C J θ₀ : ℝ} (hC : 0 < C) (hJ : 0 < J) (ht : 0 < θ₀) :
    ∃ θ η D : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ θ < 1/20 ∧ 0 < η ∧ 0 < D ∧
    ∀ᶠ s : ℝ in atTop, ∀ M K : ℝ, 1 ≤ M → M ≤ s^η → 0 ≤ K → K ≤ C * s^((1:ℝ)/1000) →
      let X := excessCost (s ^ (-4*θ)) (s ^ (20*θ₀)) (Real.exp (C * M^6)) J
      lowCost s K (s ^ θ) (Real.exp (C * M ^ 6)) + s ^ (-θ) * (C * M ^ 3)^2 +
        (s ^ (-θ))⁻¹ * chiCost ((s ^ (-θ))^2) X X ≤ D*s^(-θ/2) := by
  let θ := min θ₀ (1/40)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₀ : θ ≤ θ₀ := min_le_left _ _
  have hθ' : θ < 1/20 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ho := order_one
  refine ⟨θ, θ/12, 1288*C^2 + C^2 + (21 * Rate.coeff J + 17), hθ, hθ₀, hθ',
    by positivity, by unfold Rate.coeff; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 40),
    (tendsto_rpow_atTop (show 0 < θ/2 by positivity)).eventually
      (eventually_ge_atTop (4*C))] with s hs hH hc
  intro M K hM hm hK hk
  have hs' := zero_lt_one.trans_le hs
  have hv := Rate.volume hs hM hm
  have hB : 1 ≤ Real.exp (C * M^6) := Real.one_le_exp_iff.mpr (by positivity)
  have hBH : Real.exp (C * M^6) ≤ Real.exp (s^θ/4) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hc hv (by positivity) (by positivity)
    rw [← Real.rpow_add hs', add_halves] at h
    linarith only [h]
  have hmiddle : s^(-θ) * (C*M^3)^2 ≤ C^2 * s^(-θ/2) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ s^(-θ))).trans_eq ?_
    rw [← Real.rpow_add hs']
    ring_nf
  dsimp only
  rw [add_mul, add_mul]
  exact add_le_add
    (add_le_add ((Rate.low hs (Real.one_le_rpow hs hθ.le) hB hBH).trans
      (Rate.low_power hs hK hk hθ')) hmiddle)
    (Rate.chi_power hs hθ hθ₀ hJ hH hB hBH)

end StressTensor.Affine.Replica
end
