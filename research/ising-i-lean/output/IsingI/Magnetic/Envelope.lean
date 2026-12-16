module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A differential bound for the normalized magnetization

Apply the mean value theorem to the response at field parameter `t * s^7`
on the unit interval. The factor `s^6` in its derivative cancels the
singularity in the fifth-power estimate. There is no improper integral
and no regularity assumption on the derivative.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

/-- The two possible regimes at one mean-value point. -/
private theorem power_alternative {C w t s m d : ℝ}
    (hC : 0 < C) (hw : 0 ≤ w) (ht : 0 < t) (hs : 0 < s) (hs' : s ≤ 1)
    (hm : 0 ≤ m) (hd : 0 ≤ d)
    (he : d * (t * (7 * s ^ 6)) = m)
    (hb : (t * s ^ 7) ^ 3 * d ^ 4 ≤ C * m * (w + Real.sqrt d)) :
    m ^ 3 ≤ (2 * C * 7 ^ 4) * w * t ∨ m ^ 5 ≤ ((2 * C) ^ 2 * 7 ^ 7) * t := by
  rcases hm.eq_or_lt with rfl | hp
  · left
    rw [zero_pow (by decide : 3 ≠ 0)]
    positivity
  have hc : m ^ 3 ≤ 7 ^ 4 * C * t * s ^ 3 * (w + Real.sqrt d) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = 7 ^ 4 * t * s ^ 3 * ((t * s ^ 7) ^ 3 * d ^ 4) := by rw [← he]; ring
      _ ≤ 7 ^ 4 * t * s ^ 3 * (C * m * (w + Real.sqrt d)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  rcases le_total (Real.sqrt d) w with h | h
  · left
    calc
      m ^ 3 ≤ _ := hc
      _ ≤ 7 ^ 4 * C * t * 1 * (w + w) := by
        gcongr
        exact pow_le_one₀ hs.le hs'
      _ = _ := by ring
  · right
    have hle : m ^ 3 ≤ 7 ^ 4 * C * t * s ^ 3 * (Real.sqrt d + Real.sqrt d) :=
      hc.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = (m ^ 3) ^ 2 := by ring
      _ ≤ (7 ^ 4 * C * t * s ^ 3 * (Real.sqrt d + Real.sqrt d)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle _
      _ = (Real.sqrt d) ^ 2 * (t * (7 * s ^ 6)) * (((2 * C) ^ 2 * 7 ^ 7) * t) := by ring
      _ = _ := by rw [Real.sq_sqrt hd, he]

/-- A pointwise differential bound at positive arguments implies a cubic
or a quintic bound at the endpoint. -/
theorem response_alternative {u d : ℝ → ℝ} {C w : ℝ}
    (hC : 0 < C) (hw : 0 ≤ w)
    (hu : ∀ t, HasDerivAt u (d t) t) (hu0 : u 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ d x)
    (hb : ∀ x, 0 < x → x ^ 3 * d x ^ 4 ≤ C * u x * (w + Real.sqrt (d x)))
    {t : ℝ} (ht : 0 < t) :
    u t ^ 3 ≤ (2 * C * 7 ^ 4) * w * t ∨ u t ^ 5 ≤ ((2 * C) ^ 2 * 7 ^ 7) * t := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hu_mono : MonotoneOn u (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hu_cont.continuousOn
      (fun x _ => (hu x).hasDerivWithinAt) (fun x hx => hd x (interior_subset hx))
  let f (s : ℝ) := u (t * s ^ 7)
  let g (s : ℝ) := d (t * s ^ 7) * (t * (7 * s ^ 6))
  have hg (s : ℝ) : HasDerivAt f (g s) s := by
    have h : HasDerivAt (fun y : ℝ => t * y ^ 7) (t * (7 * s ^ 6)) s := by
      apply (((hasDerivAt_id' s).pow 7).const_mul t).congr_deriv
      norm_num
    exact HasDerivAt.comp s (hu (t * s ^ 7)) h
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    hf.continuousOn (fun s _ => hg s)
  simp only [f, g, one_pow, mul_one, zero_pow (by decide : 7 ≠ 0), mul_zero, hu0,
    sub_zero, div_one] at he
  have h₀ : 0 ≤ u t := hu0.ge.trans (hu_mono (Set.mem_Ici.mpr le_rfl) ht.le ht.le)
  have hx : 0 < t * s ^ 7 := by positivity
  have hle : u (t * s ^ 7) ≤ u t :=
    hu_mono hx.le ht.le (mul_le_of_le_one_right ht.le (pow_le_one₀ hs.le hs'.le))
  apply power_alternative hC hw ht hs hs'.le h₀ (hd _ hx.le) he
  exact (hb _ hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le)
    (add_nonneg hw (Real.sqrt_nonneg _)))

/-- Coefficient for the sum of the two powers in the response estimate. -/
def envelopeConstant (C : ℝ) :=
  max ((2 * C * 7 ^ 4) ^ ((3 : ℝ)⁻¹)) (((2 * C) ^ 2 * 7 ^ 7) ^ ((5 : ℝ)⁻¹))

theorem envelopeConstant_pos {C : ℝ} (hC : 0 < C) : 0 < envelopeConstant C := by
  unfold envelopeConstant
  positivity

/-- The cubic and quintic alternatives yield the usual two powers of the field. -/
theorem envelope_bound {C w t m : ℝ} (hC : 0 < C) (hw : 0 ≤ w) (ht : 0 < t)
    (h : m ^ 3 ≤ (2 * C * 7 ^ 4) * w * t ∨ m ^ 5 ≤ ((2 * C) ^ 2 * 7 ^ 7) * t) :
    m ≤ envelopeConstant C * (w ^ ((3 : ℝ)⁻¹) * t ^ ((3 : ℝ)⁻¹) + t ^ ((5 : ℝ)⁻¹)) := by
  rcases h with h | h
  · have hm : m ≤ ((2 * C * 7 ^ 4) * w * t) ^ ((3 : ℝ)⁻¹) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
      convert h using 1
      simpa using Real.rpow_inv_natCast_pow (n := 3)
        (x := (2 * C * 7 ^ 4) * w * t) (by positivity) (by decide)
    rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) hw, mul_assoc] at hm
    apply hm.trans
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
      (by positivity) (envelopeConstant_pos hC).le
  · have hm : m ≤ (((2 * C) ^ 2 * 7 ^ 7) * t) ^ ((5 : ℝ)⁻¹) := by
      apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
      convert h using 1
      simpa using Real.rpow_inv_natCast_pow (n := 5)
        (x := ((2 * C) ^ 2 * 7 ^ 7) * t) (by positivity) (by decide)
    rw [Real.mul_rpow (by positivity) ht.le] at hm
    exact hm.trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (by positivity))
      (by positivity) (envelopeConstant_pos hC).le)

/-- One field choice works at every scale with `w ≥ 1/27`. -/
theorem exists_small_parameter {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 1 / 27 ≤ w → ∀ m : ℝ,
      (m ^ 3 ≤ (2 * C * 7 ^ 4) * w * (c / w) ∨
       m ^ 5 ≤ ((2 * C) ^ 2 * 7 ^ 7) * (c / w)) → m ≤ ε := by
  let c := min (ε ^ 3 / (2 * C * 7 ^ 4)) (ε ^ 5 / (27 * ((2 * C) ^ 2 * 7 ^ 7)))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun w hw m hm => ?_⟩
  have hw' : 0 < w := lt_of_lt_of_le (by norm_num) hw
  rcases hm with h | h
  · apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hε.le
    apply h.trans
    rw [mul_assoc, mul_div_cancel₀ _ hw'.ne', mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  · apply le_of_pow_le_pow_left₀ (n := 5) (by decide) hε.le
    apply h.trans
    calc
      _ ≤ ((2 * C) ^ 2 * 7 ^ 7) * (c / (1 / 27)) := by gcongr
      _ = c * (27 * ((2 * C) ^ 2 * 7 ^ 7)) := by ring
      _ ≤ ε ^ 5 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end IsingI.Magnetic
end
