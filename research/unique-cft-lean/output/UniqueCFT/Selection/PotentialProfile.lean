module

public import UniqueCFT.Selection.PotentialRaw
public import UniqueCFT.Selection.PotentialTime
public import UniqueCFT.Selection.PotentialPath
import Mathlib.Tactic.Linarith

/-! An angular profile supplies a geometric sequence of apertures and
a continuous path between successive ones. Only estimates on this
one-dimensional motion are needed for the selection theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

/-- Raw two-radius readings, angular averaging density, reference
interval, exponential smoothing rate, and positive log-aperture speed.
All bounds concern the original physical reading. -/
structure AngularProfile where
  U : ℝ × ℝ → ℝ → ℝ
  ρ : ℝ → ℝ
  a : ℝ
  b : ℝ
  α : ℝ
  η : ℝ
  p : ℝ
  v : ℝ
  C : ℝ
  degree : ℕ
  kernel : 0 < α
  speed : 0 < v
  bounds : AngularBounds U a b η C degree
  density : AngleDensity ρ p
  measurable : Measurable ρ

namespace AngularProfile

variable (P : AngularProfile)

/-- Exponential decay of the physical aperture as the path advances. -/
def aperture (u : ℝ) : ℝ := P.η * exp (-(u * P.v))

/-- Aperture after i unit steps. -/
def scale (i : ℕ) : ℝ := P.aperture i

/-- Unsmeared angular table at the chosen aperture. -/
def raw (i : ℕ) := angularTable P.ρ P.U P.scale i

/-- The potential sampled in the excursion criterion. -/
def table (i : ℕ) := radiusTables P.α P.a P.b P.raw i

/-- Moving from table i to i+1 takes one unit of time. -/
def path (i : ℕ) (s u : ℝ) : ℝ :=
  radiusTable P.α P.a P.b (angularAt P.ρ P.U (P.aperture (i + u))) (s + u)

theorem positive (u : ℝ) : 0 < P.aperture u := mul_pos P.bounds.scale (exp_pos _)

theorem antitone : Antitone P.aperture :=
  fun _ _ hu => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu P.speed.le))) P.bounds.scale.le

theorem admissible (i : ℕ) : P.scale i ∈ Ioc 0 P.η := by
  have h := P.antitone (Nat.cast_nonneg i)
  refine ⟨P.positive i, ?_⟩
  simpa only [scale, aperture, zero_mul, neg_zero, exp_zero, mul_one] using h

theorem small : Tendsto P.scale atTop (𝓝[>] 0) := by
  have hq : 0 ≤ exp (-P.v) := (exp_pos _).le
  have hq' : exp (-P.v) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr P.speed)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul P.η
  rw [mul_zero] at hlim
  refine tendsto_nhdsWithin_iff.mpr ⟨hlim.congr ?_, Eventually.of_forall fun i => P.positive i⟩
  intro i
  rw [← Real.exp_natCast_mul, mul_neg]
  rfl

theorem growth (i : ℕ) : RadiusGrowth (P.raw i) P.a P.b P.C P.degree :=
  P.bounds.growth P.density P.measurable (P.admissible i)

theorem data (i : ℕ) : RadiusData P.α P.a P.b (P.raw i) :=
  (P.growth i).data P.kernel

theorem polynomial (i : ℕ) : PolynomialUpper (sample (P.table i)) :=
  (P.growth i).polynomial P.kernel

theorem differentiable (i : ℕ) : Differentiable ℝ (P.table i) :=
  (P.data i).differentiable P.kernel

theorem order (i j : ℕ) (h : i ≤ j) (t : ℝ) : P.table j t ≤ P.table i t :=
  P.bounds.table_order P.density P.measurable P.kernel (P.admissible j).1
    (P.admissible i).2 (P.antitone (Nat.cast_le.mpr h)) t

theorem path_zero (i : ℕ) (s : ℝ) : P.path i s 0 = P.table i s := by
  rw [path, add_zero, add_zero]
  rfl

theorem path_one (i : ℕ) (s : ℝ) : P.path i s 1 = P.table (i + 1) (s + 1) := by
  rw [path, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  rfl

/-- Moving a nonnegative distance only decreases the reading compared
with advancing time at the original aperture. -/
theorem path_le (i : ℕ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) : P.path i s u ≤ P.table i (s + u) :=
  P.bounds.table_order P.density P.measurable P.kernel (P.positive _)
    (P.admissible i).2 (P.antitone (le_add_of_nonneg_right hu)) _

/-- A finite-increment estimate along the moving path controls the
ordinary derivative at its initial aperture. -/
theorem fixed_lower (i : ℕ) (s : ℝ) {e : ℝ}
    (h : ∀ u ∈ Ioc (0 : ℝ) 1, P.table i s ≤ P.path i s u + e * u) :
    -e ≤ deriv (P.table i) s := by
  apply ge_of_tendsto ((P.differentiable i s).hasDerivAt.tendsto_slope_zero_right)
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [smul_eq_mul]
  apply (le_inv_mul_iff₀ hu.1).mpr
  linarith only [h u hu, P.path_le i s hu.1.le]

end AngularProfile
end UniqueCFT.Selection
end
