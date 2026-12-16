module

public import UniqueCFT.Selection.FiniteArm.Motion
public import UniqueCFT.Selection.PotentialShift

/-!
# The two-radius transport estimate

The positive part of each shifted slope pays for the possibly large
lattice envelope. Only the bounded strip term and the small negative
part of the slope remain in the power error.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real

variable {P : AngularProfile} {S W : ℝ → ℝ → ℝ} {x J : ℝ → ℝ}
  {B C D K c ν r : ℝ}

/-- Two independent shifts of the same physical time. -/
def paired (S : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (ε t : ℝ) (z : ℝ × ℝ) :=
  S ε (t+z.1) - x (t+z.1) + (S ε (t+z.2) - x (t+z.2))

/-- Averaged input from the physical angular transport inequality.
The two multiplier labels range over the original square. -/
structure Transport (P : AngularProfile) (S : ℝ → ℝ → ℝ) (x J : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (B D K c r : ℝ) : Prop where
  width : P.η ≤ 1
  exponent : 0 < r
  gain : 0 < c
  envelope : 0 ≤ B
  cost : 0 ≤ K
  strip : 0 ≤ D
  small : K * P.η ^ r * B ≤ π
  bounded : ∀ t, x t ≤ D
  dominates : ∀ ε ∈ Ioc 0 P.η, ∀ t, ∀ ξ ∈ Icc P.a P.b,
    1 + J t ≤ B * (1 + S ε (t+ξ))
  nonneg : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ W ε t
  integrable : ∀ ε ∈ Ioc 0 P.η, ∀ t, Integrable (paired S x ε t) (labelSquare P.a P.b)
  derivative : ∀ ε ∈ Ioc 0 P.η, ∀ t,
    π/2 * (∫ z, paired S x ε t z ∂labelSquare P.a P.b) + c * W ε t -
      K * ε ^ r * (1 + J t) ≤ deriv (P.read ε) t - P.v * P.penalty ε t

private theorem scalar {d₁ d₂ e J R : ℝ}
    (h₁ : -e ≤ d₁) (h₂ : -e ≤ d₂) (he : 0 ≤ e)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hsmall : R * B ≤ π)
    (ha : 1 + J ≤ B * (1 + D + d₁)) (hb : 1 + J ≤ B * (1 + D + d₂)) :
    -(π * e + R * B * (1+D)) ≤ π/2 * (d₁+d₂) - R * (1+J) := by
  have hs : -2*e ≤ d₁+d₂ := by linarith only [h₁,h₂]
  have hdrop := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hsmall)
  have he' := mul_nonneg (mul_nonneg hR hB) he
  linarith only [mul_le_mul_of_nonneg_left ha hR,mul_le_mul_of_nonneg_left hb hR,hdrop,he']

/-- Absorb the upper envelope before forming the two-radius average. -/
theorem Transport.motion (h : Transport P S x J W B D K c r)
    (hl : LateLower (fun ε t => S ε t - x t) P.η C ν)
    (hC : 0 ≤ C) (hν : 0 < ν) (hr : ν ≤ r) :
    MovingLower P W c (π*C + K*B*(1+D)) ν := by
  have hB := h.envelope
  have hD := h.strip
  have hK := h.cost
  refine ⟨h.gain,by positivity,hν,h.nonneg,?_⟩
  intro ε₀ h₀
  filter_upwards [hl.shift P.a h₀] with t ht ε hε
  have he := h₀.trans_le hε.1
  have ho : ε ∈ Ioc 0 P.η := ⟨he,hε.2⟩
  have hq : K * ε ^ r * B ≤ π :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow he.le hε.2 h.exponent.le) hK) hB) h.small
  have hu (ξ : ℝ) (hξ : ξ ∈ Ioo P.a P.b) :
      1 + J t ≤ B * (1 + D + (S ε (t+ξ) - x (t+ξ))) :=
    (h.dominates ε ho t ξ ⟨hξ.1.le,hξ.2.le⟩).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h.bounded (t+ξ)]) hB)
  let Y := paired S x ε t
  let E := π * (C * ε ^ ν) + K * ε ^ r * B * (1+D)
  let R := K * ε ^ r * (1 + J t)
  let μ := labelSquare P.a P.b
  have : IsProbabilityMeasure μ := labelSquare.probability P.bounds.width
  have hp : ∀ᵐ z ∂μ, -E ≤ π/2 * Y z - R := by
    filter_upwards [labelSquare.interior P.a P.b] with z hz
    exact scalar (ht ε hε _ hz.1.1.le) (ht ε hε _ hz.2.1.le)
      (by positivity) (by positivity) hB hq (hu _ hz.1) (hu _ hz.2)
  have hy : Integrable Y μ := h.integrable ε ho t
  have hb := integral_mono_ae (integrable_const (-E : ℝ))
    ((hy.const_mul (π/2)).sub (integrable_const R)) hp
  simp only [Pi.sub_apply,integral_sub (hy.const_mul (π/2)) (integrable_const R),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hb
  have hE : E ≤ (π*C + K*B*(1+D)) * ε ^ ν := by
    have hs := Real.rpow_le_rpow_of_exponent_ge he (hε.2.trans h.width) hr
    unfold E
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K * B * (1+D))]
  refine le_trans ?_ (h.derivative ε ho t)
  change c * W ε t - _ ≤ π/2 * (∫ z, Y z ∂μ) + c * W ε t - R
  linarith only [hb,hE]

end UniqueCFT.Selection.FiniteArm
end
