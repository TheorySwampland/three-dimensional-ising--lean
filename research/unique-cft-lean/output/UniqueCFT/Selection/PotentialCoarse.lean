module

public import UniqueCFT.Selection.PotentialUpper
public import UniqueCFT.Selection.PotentialMotion
public import UniqueCFT.Selection.Loop.Prefix
import Mathlib.Tactic.Linarith

/-! From the one-sided loop estimate to arbitrarily late upper bounds.
The log-time average of the straight contact rate is used only through
its cumulative estimate. One fixed aperture suffices for all finer ones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Interval Topology

variable {P : AngularProfile} {T : ℕ → ℕ} {A q B D L : ℝ}
  {i : ℕ} {χ : ℝ × ℝ → ℝ} {Y V : ℝ → ℝ} {W : ℝ → ℝ → ℝ}

/-- A separate coefficient of the straight contact rate is allowed.
The one-sided slope absorbs the difference between the coefficients. -/
theorem MovingControl.cofinal_of_smooth (h : MovingControl P T A q)
    {Y₀ Y₁ c₀ c₁ c₂ : ℝ} (hy : Loop.LinearIntegral Y Y₀ Y₁)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hu : ∀ᶠ t in atTop, P.table i t ≤
      c₀ + c₁ * Loop.smooth P.α Y t + c₂ * deriv (P.table i) t) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨N, hs⟩ := h.slope_at i
  let C := c₂ + c₁ + 1
  have hC : 0 < C := by unfold C; linarith only [hc₁, hc₂]
  let K := c₀ + (c₁ + 1) * (A * q ^ i)
  refine h.cofinal (Y := Loop.smooth P.α Y) (i := i) (a := 0)
    (B := K / C) hC (Eventually.of_forall fun n => hy.interval P.kernel (Nat.cast_nonneg n))
    (Eventually.of_forall fun n => hy.cumulative P.kernel (Nat.cast_nonneg n)) ?_
  filter_upwards [hu, eventually_ge_atTop (N : ℝ)] with t ht ht'
  have h₁ := mul_nonneg (add_nonneg hc₂ zero_le_one)
    (Loop.smooth_nonneg P.kernel hy.nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (hs.lower t ht') (add_nonneg hc₁ zero_le_one)
  rw [mul_add, mul_add, mul_div_cancel₀ _ hC.ne']
  unfold C K
  linarith only [ht, h₁, h₂]

/-- Nonnegative angular work and a slice error at one fixed aperture.
Their sum is charged to an affine function of the signed derivative,
with coefficients that may depend on this aperture. -/
structure CoarseBudget (P : AngularProfile) (i : ℕ) (D : ℝ)
    (V : ℝ → ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  factor : 0 ≤ D
  density : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ V u ∧ P.ρ u ≤ D * V u
  work : ∀ᶠ t in atTop,
    IntervalIntegrable (fun u => V u * W t (P.scale i * u)) volume 0 1 ∧
      ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ W t (P.scale i * u)
  cost : ∃ c₀ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ᶠ t in atTop, ∃ (r : ℝ) (G J : ℝ × ℝ → ℝ),
    SquareSlope (radiusAverage P.α (P.raw i) t) G J P.a P.b r ∧
    angularWork V W (P.scale i) t + r ≤ c₀ + c₁ * deriv (P.table i) t

/-- A one-sided bound for the loop reading at almost every physical
angle in one fixed band yields the cofinal bounds required by selection. -/
theorem MovingControl.cofinal_of_loop (h : MovingControl P T A q)
    {Y₀ Y₁ c₀ c₁ : ℝ} (hy : Loop.LinearIntegral Y Y₀ Y₁)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V W) (hL : 0 ≤ L) (hc₁ : 0 ≤ c₁)
    (hu : ∀ᶠ t : ℝ in atTop, ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      fixedAngle P.α P.a P.b χ P.U t β ≤ c₀ + c₁ * Loop.smooth P.α Y t + L * W t β) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨d₀, d₁, hd, hcost⟩ := hz.cost
  let J₀ := angleCost P.p * (L * D)
  let K := B * (P.b - P.a)
  let C := J₀ + 4 * K
  have hJ : 0 ≤ J₀ := mul_nonneg (angleCost_pos P.density.pos).le (mul_nonneg hL hz.factor)
  have hK : 0 ≤ K := mul_nonneg hc.nonneg (sub_nonneg.mpr hc.width.le)
  have hC : 0 ≤ C := add_nonneg hJ (mul_nonneg (by norm_num) hK)
  refine h.cofinal_of_smooth (i := i) (c₀ := c₀ + C * d₀)
    (c₂ := K + C * d₁) hy hc₁ (add_nonneg hK (mul_nonneg hC hd)) ?_
  filter_upwards [hz.work, hcost, hu] with t ht hct hut
  obtain ⟨r, G, J, hs, hsum⟩ := hct
  have hv : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ V u ∧ P.ρ u ≤ D * V u ∧ 0 ≤ W t (P.scale i * u) :=
    (hz.density.and ht.2).mono fun _ hh => ⟨hh.1.1, hh.1.2, hh.2⟩
  have hw : 0 ≤ angularWork V W (P.scale i) t := by
    rw [angularWork, intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (hv.mono fun _ hh => mul_nonneg hh.1 hh.2.2))
  have hupper := P.upper i t hc hn hz.factor hL ht.1 hv hut hs
  have hpay := mul_le_mul_of_nonneg_left hsum hC
  have h₁ := mul_nonneg hJ hs.nonneg
  have h₂ := mul_nonneg hK hw
  unfold C J₀ K at *
  linarith only [hupper, hpay, h₁, h₂]

end UniqueCFT.Selection
end
