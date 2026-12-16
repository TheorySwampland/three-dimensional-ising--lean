module

public import UniqueCFT.Conformal.Pressure.Split.Control
public import UniqueCFT.Conformal.Pressure.Average.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! No form-domain assumption on the two middle vectors is needed.
The fourth-root estimate controls their energy approximants uniformly,
and the small-o displacement of the endpoints removes the entire error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
namespace Square

variable (p : Square M v) (h : HST M Ω U A)

include h

private theorem right_le {x : H} (hx : cost A x ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    rightEnergy U r x ≤ (cost A x).toReal := by
  have he := ENNReal.toReal_mono hx (cost_average_le h.positive hr x)
  rwa [cost_average h.positive hr, ENNReal.toReal_ofReal (rightEnergy_nonneg h.positive hr x)] at he

theorem balance (hv : cost A v ≠ ⊤) (hw : cost A p.w ≠ ⊤)
    (hshift : ∀ {x : H}, cost A x ≠ ⊤ → ∀ {t : ℝ}, 0 ≤ t →
      ‖U t x - x‖ ^ 2 ≤ 2 * t * (cost A x).toReal)
    (hsmall : ∀ {x : H}, cost A x ≠ ⊤ →
      Tendsto (fun t : ℝ => ‖U t x - x‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0))
    (hlim : ∀ x, Tendsto (fun r => cost A (average U r x)) (𝓝[>] 0) (𝓝 (cost A x))) :
    cost A p.a + cost A p.b ≤ cost A v + cost A p.w := by
  let E := (cost A v).toReal + (cost A p.w).toReal
  let C := E + 2
  let D := Real.sqrt (1156 * C + 2312 ^ 2)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have he (s : ℝ) (hs : 0 < s) : rightEnergy U s v + rightEnergy U s p.w ≤ E :=
    add_le_add (right_le h hv hs) (right_le h hw hs)
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 r, ‖U t p.b - p.b‖ ≤ D * Real.sqrt r := by
    have hc : 0 ≤ C := by unfold C E; positivity
    filter_upwards [self_mem_nhdsWithin, shift_interval v (hsmall hv) zero_lt_one,
      shift_interval p.w (hsmall hw) zero_lt_one] with r hr hz hz'
    simp only [one_mul] at hz hz'
    exact p.close_bound h hr hc hz hz' (fun s hs => add_le_add_left (he s hs.1) _)
      (average_control h.positive hshift p.b hr)
  have he' : Tendsto (fun k : ℝ => ENNReal.ofReal (E + 2*k^2 + 4*k*D)) (𝓝[>] 0)
      (𝓝 (cost A v + cost A p.w)) := by
    have ht : Continuous (fun k : ℝ => E + 2*k^2 + 4*k*D) := by fun_prop
    have hl := ENNReal.tendsto_ofReal (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    simpa only [E, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hv, ENNReal.ofReal_toReal hw] using hl
  apply ge_of_tendsto he'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  apply le_of_tendsto ((hlim p.a).add (hlim p.b))
  filter_upwards [self_mem_nhdsWithin, hb, shift_interval v (hsmall hv) hk',
    shift_interval p.w (hsmall hw) hk'] with r hr h₁ h₂ h₃
  have hr' : 0 < r := hr
  rw [cost_average h.positive hr', cost_average h.positive hr',
    ← ENNReal.ofReal_add (rightEnergy_nonneg h.positive hr' p.a)
      (rightEnergy_nonneg h.positive hr' p.b)]
  apply ENNReal.ofReal_le_ofReal
  have ha := p.short_bound h hr' hk'.le (mul_nonneg hd (Real.sqrt_nonneg r))
    (fun t ht => (h₂ t ht).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hk'.le))
    (fun t ht => (h₃ t ht).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hk'.le)) h₁
  rw [← mul_assoc (4*k) D, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hr').ne'] at ha
  exact ha.trans (add_le_add_left (add_le_add_left (he r hr') _) _)

end Square
end UniqueCFT.Entropy.Pressure
end

