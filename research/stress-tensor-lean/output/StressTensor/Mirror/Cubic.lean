module

public import StressTensor.Mirror.Fixed

/-! Exact regular variation of every fixed stencil's exterior norm.
The rough cube bounds and the multiplicative law of ratios already
determine the index, without a fixed amplitude or a rate of convergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

private theorem bounded_character {q : ℝ → ℝ} {C : ℝ}
    (hm : ∀ s t, 0 < s → 0 < t → q (s*t) = q s * q t)
    (he : q 1 = 1) (hp : ∀ s, 0 < s → 0 ≤ q s)
    (hu : ∀ s, 0 < s → q s ≤ C) {s : ℝ} (hs : 0 < s) : q s = 1 := by
  have h (t : ℝ) (ht : 0 < t) : q t ≤ 1 := by
    by_contra! hn
    obtain ⟨n, h'⟩ := pow_unbounded_of_one_lt C hn
    have hpow (m : ℕ) : q (t^m) = q t ^ m := by
      induction m with
      | zero => rw [pow_zero, he, pow_zero]
      | succ m ih => rw [pow_succ, hm _ _ (pow_pos ht _) ht, ih, pow_succ]
    exact h'.not_ge ((hpow n).symm.trans_le (hu _ (pow_pos ht _)))
  apply le_antisymm (h s hs)
  calc
    1 = q (s * s⁻¹) := by rw [mul_inv_cancel₀ hs.ne', he]
    _ = q s * q s⁻¹ := hm _ _ hs (inv_pos.mpr hs)
    _ ≤ q s := mul_le_of_le_one_right (hp s hs) (h _ (inv_pos.mpr hs))

theorem cubic_ratio {u a : ℝ → ℝ} {C : ℝ}
    (ha : ∀ᶠ t : ℝ in atTop, 0 < a t)
    (hu : ∀ t : ℝ, 0 < t → 0 < u t ∧ t ^ 3 * u t ≤ C)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun R : ℝ => a (t*R) / a R) atTop (𝓝 (u t)))
    {s : ℝ} (hs : 0 < s) : u s = (s ^ 3)⁻¹ := by
  have hm (r t : ℝ) (hr : 0 < r) (ht : 0 < t) : u (r*t) = u r * u t := by
    have ht' : Tendsto (fun R : ℝ => t*R) atTop atTop := tendsto_id.const_mul_atTop ht
    refine tendsto_nhds_unique_of_eventuallyEq (h _ (mul_pos hr ht))
      (((h r hr).comp ht').mul (h t ht)) ?_
    filter_upwards [ht'.eventually ha] with R hR
    simp only [Function.comp_apply, mul_assoc, div_mul_div_cancel₀ (ne_of_gt hR)]
  have h₁ : u 1 = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (h _ one_pos) tendsto_const_nhds
    filter_upwards [ha] with R hR
    rw [one_mul, div_self hR.ne']
  have he : s^3 * u s = 1 := by
    refine bounded_character (q := fun t => t^3 * u t) ?_ ?_ ?_ (fun t ht => (hu t ht).2) hs
    · intro r t hr ht
      rw [mul_pow, hm r t hr ht, mul_mul_mul_comm]
    · rw [one_pow, one_mul, h₁]
    exact fun t ht => (mul_pos (pow_pos ht 3) (hu t ht).1).le
  exact mul_left_cancel₀ (pow_pos hs 3).ne' (he.trans (mul_inv_cancel₀ (pow_pos hs 3).ne').symm)

namespace Frame

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ ρ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}
    (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hn : P.W Native.face ≠ 0)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : 0 < σ * c)
    (hv : Joint.MagneticFamily ν p μ z V)
    (hf : IsFullScalingLimit ν p μ) (hsign : σ = 1 ∨ σ = -1)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P)) (hpar : Admissible B κ δ)

include hn hfu hc hv hf hsign hl hpar

theorem fixed_ratio_cubic (f : ℕ) (hr : 0 < ρ) :
    Tendsto (fun R : ℝ => magnitude ν (k.supported f) (ρ * R) /
      magnitude ν (k.supported f) R) atTop (𝓝 ((ρ^3)⁻¹)) := by
  have hg := fixed_growth hcf hn hfu hc hv hf hsign hl hpar f
  have ha := (retained hf hcf.1 hl.line hpar _ (k.character f) hg).mono fun _ h => h.1
  have h (t : ℝ) (ht : 0 < t) := fixed_ratio hcf hn hfu hc hv hf hsign hl hpar f ht
  refine (cubic_ratio (C := 1 / ‖k.vector P 1‖) ha ?_ h hr) ▸ h ρ hr
  intro t ht
  have hp := hl.positive one_pos
  refine ⟨div_pos (hl.positive ht) hp, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
  exact (mul_le_mul_of_nonneg_left (hl.bound t ht).2 (pow_pos ht 3).le).trans_eq
    (mul_inv_cancel₀ (pow_pos ht 3).ne')

end Frame
end StressTensor.Mirror
end
