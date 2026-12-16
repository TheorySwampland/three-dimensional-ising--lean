module

public import UniqueCFT.Selection.PotentialCap
public import UniqueCFT.Selection.PotentialWorkMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Angular weights for the two isolated-wedge errors in the transport
estimate. The far contribution gains a factor p after averaging, while
the very short initial segment gains a power of the aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter Real
open scoped Interval

/-- Largest normalized angle contributing to the far integral. -/
def farEnd (c ε θ : ℝ) := min 1 (θ / ε / c)

/-- The term β / θ on the region cβ ≤ θ, where β = εu. -/
def farCharge (c ε u θ : ℝ) :=
  if u ≤ farEnd c ε θ then ε / θ * u else 0

/-- The term θ^q on the region θ ≤ β/4. -/
def nearCharge (q ε u θ : ℝ) :=
  if θ ≤ ε * u / 4 then θ ^ q else 0

variable {p q c ε θ u : ℝ}

theorem farEnd.mem (hc : 0 < c) (hε : 0 < ε) (hθ : 0 < θ) :
    farEnd c ε θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem farCharge.region (hε : 0 < ε) (hc : 0 < c) (hu : u ≤ 1) :
    u ≤ farEnd c ε θ ↔ c * (ε * u) ≤ θ := by
  rw [farEnd, le_min_iff, and_iff_right hu, le_div_iff₀ hc, le_div_iff₀ hε]
  ring_nf

theorem farCharge.nonneg (c : ℝ) (hε : 0 < ε) (hθ : 0 < θ) (hu : 0 ≤ u) :
    0 ≤ farCharge c ε u θ := by
  unfold farCharge
  split <;> positivity

theorem nearCharge.nonneg (q ε u : ℝ) (hθ : 0 < θ) : 0 ≤ nearCharge q ε u θ := by
  unfold nearCharge
  split <;> positivity

/-- A single inequality for both branches of the small-angle weight. -/
theorem nearCharge.bound (hp : 0 < p) (hq : p ≤ q) (hε : 0 < ε) (hθ : 0 < θ)
    (hu : u ≤ 1) : nearCharge q ε u θ ≤ ε ^ q * capWeight p ε θ := by
  unfold nearCharge
  split
  next h =>
    have hle : θ ≤ ε := by linarith only [h, mul_le_of_le_one_right hε.le hu, hε]
    have hr := div_pos hθ hε
    have hr' := (div_le_one hε).mpr hle
    have hpow := rpow_le_rpow_of_exponent_ge hr hr' hq
    have hmin : (θ / ε) ^ q ≤ capWeight p ε θ := le_min hpow
      ((rpow_le_one hr.le hr' (hp.le.trans hq)).trans ((one_le_div hθ).mpr hle))
    exact (show θ ^ q = ε ^ q * (θ / ε) ^ q by
      rw [← mul_rpow hε.le hr.le, mul_div_cancel₀ _ hε.ne']).le.trans
      (mul_le_mul_of_nonneg_left hmin (rpow_nonneg hε.le _))
  next => exact mul_nonneg (rpow_nonneg hε.le _) (capWeight.nonneg p hε hθ)

/-- The upper bound c ≤ 1 is harmless, as decreasing c enlarges the
far integration region. -/
theorem farEnd.bound (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hθ : 0 < θ) :
    ε / θ * (4 * p * farEnd c ε θ * (farEnd c ε θ) ^ p) ≤
      4 * p / c ^ 2 * capWeight p ε θ := by
  let r := farEnd c ε θ
  have hr : 0 ≤ r := (farEnd.mem hc hε hθ).1
  have hr' : r ≤ 1 := (farEnd.mem hc hε hθ).2
  have hl : r ≤ θ / ε / c := min_le_right _ _
  have hh : r ^ p ≤ (θ / ε) ^ p / c := by
    have hpow := rpow_le_rpow hr hl hp.le
    rw [Real.div_rpow (div_pos hθ hε).le hc.le] at hpow
    have he : c ≤ c ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc hc' hp'
    exact hpow.trans (div_le_div_of_nonneg_left (by positivity) hc he)
  have hpow := Real.rpow_le_one hr hr' hp.le
  have hmin := mul_min_of_nonneg ((θ / ε) ^ p) (ε / θ)
    (by positivity : (0 : ℝ) ≤ 4 * p / c ^ 2)
  rw [capWeight, hmin]
  refine le_min ?_ ?_
  · have hmul := mul_le_mul hl hh (rpow_nonneg hr p) (by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ε / θ * (4 * p))
    change ε / θ * (4 * p * r * r ^ p) ≤ _
    refine le_trans (show ε / θ * (4 * p * r * r ^ p) = ε / θ * (4 * p) * (r * r ^ p) by ring).le
      (hmul'.trans_eq ?_)
    field_simp
  · have hmul := mul_le_of_le_one_right hr hpow
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc'
    have hle : r * r ^ p ≤ 1 / c ^ 2 :=
      (hmul.trans hr').trans ((one_le_div (pow_pos hc _)).mpr hc2)
    refine (show ε / θ * (4 * p * r * r ^ p) = ε / θ * (4 * p) * (r * r ^ p) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε / θ * (4 * p))).trans_eq ?_)
    ring

/-- The normalized angular integral of the far error has an explicit
factor of the small exponent. -/
theorem farCharge.average (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hθ : 0 < θ) :
    (∫ u in (0 : ℝ)..1, workDensity p u * farCharge c ε u θ) ≤
      4 * p / c ^ 2 * capWeight p ε θ := by
  have he : (fun u => workDensity p u * farCharge c ε u θ) =
      {u | u ≤ farEnd c ε θ}.indicator (fun u => ε / θ * (u * workDensity p u)) := by
    funext x
    by_cases hx : x ≤ farEnd c ε θ
    · simp only [indicator_of_mem (show x ∈ {u | u ≤ farEnd c ε θ} from hx), farCharge,
        ite_eq_left hx]
      ring
    · simp [farCharge, hx]
  rw [he, intervalIntegral.integral_indicator (farEnd.mem hc hε hθ),
    intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (workDensity.first_bound hp hp' (farEnd.mem hc hε hθ))
    (div_pos hε hθ).le).trans (farEnd.bound hp hp' hc hc' hε hθ)

end UniqueCFT.Selection
end
