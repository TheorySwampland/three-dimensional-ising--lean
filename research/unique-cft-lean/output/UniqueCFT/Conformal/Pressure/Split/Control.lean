module

public import UniqueCFT.Conformal.Pressure.Split.Estimate
public import UniqueCFT.Conformal.Pressure.Split.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Energy control of the averages gives a fourth-root modulus.
Together with the phase estimate this improves the modulus to a
square-root bound for the intermediate vector itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
namespace Square

variable (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)

include h in
theorem average_control
    (hshift : ∀ {x : H}, cost A x ≠ ⊤ → ∀ {t : ℝ}, 0 ≤ t →
      ‖U t x - x‖ ^ 2 ≤ 2 * t * (cost A x).toReal)
    (x : H) {r : ℝ} (hr : 0 < r) (L : ℝ) (hl : 0 ≤ L)
    (hs : ∀ s ∈ Ioc 0 r, s * rightEnergy U s x ≤ L * Real.sqrt s) :
    ∀ t ∈ Icc 0 r, ‖U t x - x‖ ≤ 17 * Real.sqrt (2*L) * Real.sqrt (Real.sqrt r) := by
  have ha (s : ℝ) (hs' : 0 < s) (hsr : s ≤ r) (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
      ‖U t (average U s x) - average U s x‖ ≤ Real.sqrt (2*L) * Real.sqrt (Real.sqrt s) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h₁ := hshift (cost_average_ne_top h hs' x) ht
    rw [cost_average h hs', ENNReal.toReal_ofReal (rightEnergy_nonneg h hs' x)] at h₁
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts zero_le_two)
      (rightEnergy_nonneg h hs' x)).trans
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs s ⟨hs',hsr⟩) zero_le_two
  have he : ‖average U r x - x‖ ≤ 8 * Real.sqrt (2*L) * Real.sqrt (Real.sqrt r) := by
    refine dyadic_bound (average_tendsto h x) hr (Real.sqrt_nonneg _) ?_
    intro s hs' hsr
    rw [average_half h x hs']
    have hm := half_le_self hs'.le
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2 : ℝ) ≤ 1)).trans
      ((ha _ (half_pos hs') (hm.trans hsr) _ (half_pos hs').le le_rfl).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hm))
          (Real.sqrt_nonneg _)))
  intro t ht
  have ht' := ha r hr le_rfl t ht.1 ht.2
  calc
    _ ≤ ‖U t x - U t (average U r x)‖ +
        (‖U t (average U r x) - average U r x‖ + ‖average U r x - x‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ _ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev x]
      linarith only [he, ht']

omit [CompleteSpace H] in
/-- A small-o estimate is uniform on every sufficiently small
one-sided interval, including its starting point. -/
theorem shift_interval (x : H) (hs : Tendsto (fun t : ℝ => ‖U t x - x‖ ^ 2 / t)
    (𝓝[>] 0) (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 r, ‖U t x - x‖ ≤ k * Real.sqrt t := by
  have hc := hs.eventually (gt_mem_nhds (show 0 < k^2 by positivity))
  obtain ⟨δ,hδ,hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr
  intro t ht
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · subst t
    simp
  have he : ‖U t x - x‖ ^ 2 / t < k^2 := hc ⟨ht₀,ht.2.trans_lt hr⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt ht₀.le]
  exact (div_lt_iff₀ ht₀).mp he |>.le

end Square
end UniqueCFT.Entropy.Pressure
end

