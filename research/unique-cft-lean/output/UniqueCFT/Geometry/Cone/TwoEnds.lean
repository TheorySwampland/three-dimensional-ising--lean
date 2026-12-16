module

public import UniqueCFT.Geometry.Cone.Moment
public import UniqueCFT.Geometry.Cone.Ray
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Two cap formulas on long intervals, centered by an explicit particular
solution. The two ray integrals have the same residual function of the
ordered pair of endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set UniqueCFT.Abel
open scoped Real

/-- Data of both cap identities for a fixed time axis. The reading is
parameterized by the lower endpoint and the length. -/
structure TwoEnds (a p : ℝ) (q : ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop where
  base : 0 ≤ a
  positive : ∀ T, 0 ≤ q T
  measurable : Measurable (fun w : ℝ × ℝ => L w.1 w.2)
  inclusion : ∀ x y u v : ℝ, a < y - x → u ≤ x → y ≤ v → L x (y - x) ≤ L u (v - u)
  forward : ∀ T t : ℝ, a < t → AverageAt (L T) t (p * t - q (T + t) / t)
  backward : ∀ T t : ℝ, a < t →
    AverageAt (fun r => L (T - r) r) t (p * t - q (T - t) / t)

/-- Reading with the quadratic particular solution removed, divided by
the interval length, with zero extension at equal endpoints. -/
def residual (p : ℝ) (L : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (L x (y - x) - -2 * p * x * y / (y - x)) / (y - x)

/-- Value of the ray integral after centering. -/
def rayValue (f : ℝ → ℝ) (x d : ℝ) : ℝ :=
  -π * f x / (d * Real.sqrt d)

variable {a p : ℝ} {q : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {x y : ℝ}

/-- Outward monotonicity at a fixed lower endpoint. -/
theorem TwoEnds.monotone (h : TwoEnds a p q L) (x : ℝ) :
    MonotoneOn (L x) (Ioi a) := by
  intro u hu v _ huv
  simpa only [add_sub_cancel_left] using h.inclusion x (x + u) x (x + v)
    (by simpa only [add_sub_cancel_left] using (show a < u from hu)) le_rfl (add_le_add_right huv _)

/-- Positivity of the cap deficit and monotonicity bound the reading by
the linear term on the whole long-interval domain. -/
theorem TwoEnds.upper (h : TwoEnds a p q L) (x t : ℝ) (ht : a < t) :
    L x t ≤ p * t :=
  ((h.forward x t ht).le (h.base.trans_lt ht)
    ((h.monotone x).mono (Ici_subset_Ioi.mpr ht))).trans
      (sub_le_self _ (div_nonneg (h.positive _) (h.base.trans ht.le)))

/-- The residual is measurable jointly in both endpoints. -/
theorem TwoEnds.measurable_residual (h : TwoEnds a p q L) :
    Measurable (fun w : ℝ × ℝ => residual p L w.1 w.2) := by
  have hm : Measurable (fun w : ℝ × ℝ => L w.1 (w.2 - w.1)) :=
    h.measurable.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  unfold residual
  exact (hm.sub (by fun_prop)).div (by fun_prop)

/-- Upper-end ray at fixed lower endpoint. -/
theorem TwoEnds.right_ray (h : TwoEnds a p q L) (hxy : a < y - x) :
    Integrable (fun z => residual p L x z * kernel (z - y)) ∧
      (∫ z, residual p L x z * kernel (z - y)) =
        rayValue (fun T => q T - p * T^2) y (y - x) := by
  have hd := h.base.trans_lt hxy
  have h₁ := (h.forward x _ hxy).sub (average_affine hd (-2 * p * x) (-2 * p * x^2))
  obtain ⟨hi, hv⟩ := h₁.ray hd
  let g (u : ℝ) := (L x u - (-2 * p * x + -2 * p * x^2 / u)) / u * kernel (u - (y - x))
  have he : (fun z => residual p L x z * kernel (z - y)) = fun z => g (z - x) := by
    funext z
    unfold residual g
    rw [show z - x - (y - x) = z - y by ring]
    by_cases hz : z - x = 0
    · simp only [hz, div_zero]
    · field_simp
      ring
  rw [he, integral_sub_right_eq_self]
  refine ⟨hi.comp_sub_right x, hv.trans ?_⟩
  unfold rayValue
  rw [add_sub_cancel]
  field_simp
  ring

/-- Lower-end ray at fixed upper endpoint. -/
theorem TwoEnds.left_ray (h : TwoEnds a p q L) (hxy : a < y - x) :
    Integrable (fun r => residual p L r y * kernel (x - r)) ∧
      (∫ r, residual p L r y * kernel (x - r)) =
        rayValue (fun T => q T - p * T^2) x (y - x) := by
  have hd := h.base.trans_lt hxy
  have h₁ := (h.backward y _ hxy).sub (average_affine hd (2 * p * y) (-2 * p * y^2))
  obtain ⟨hi, hv⟩ := h₁.ray hd
  let g (u : ℝ) := (L (y - u) u - (2 * p * y + -2 * p * y^2 / u)) / u * kernel (u - (y - x))
  have he : (fun r => residual p L r y * kernel (x - r)) = fun r => g (y - r) := by
    funext r
    unfold residual g
    rw [show y - r - (y - x) = x - r by ring, sub_sub_cancel]
    by_cases hr : y - r = 0
    · simp only [hr, div_zero]
    · field_simp
      ring
  rw [he, integral_sub_left_eq_self]
  refine ⟨hi.comp_sub_left y, hv.trans ?_⟩
  unfold rayValue
  rw [sub_sub_cancel]
  field_simp
  ring

end UniqueCFT.Geometry.Cone
end
