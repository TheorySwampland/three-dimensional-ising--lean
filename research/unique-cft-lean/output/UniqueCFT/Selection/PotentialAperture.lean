module

public import UniqueCFT.Selection.PotentialPath
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! The moving-aperture differential estimate in logarithmic coordinates.
The second coordinate r increases as the physical aperture decreases,
so a path at speed v has tangent (1,v). Its error decays as exp (−ν r).
The same estimate controls the stationary table by monotonicity in r. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

/-- Samples of F at geometric apertures. The logarithmic step is τv. -/
def logTable (F : ℝ × ℝ → ℝ) (v τ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  F (t, (i : ℝ) * (τ * v))

/-- The error factor per logarithmic step. -/
def geometricRatio (v τ ν : ℝ) : ℝ := Real.exp (-(ν * (τ * v)))

/-- One-sided derivative comparison for a moving angular cutoff. The
threshold for smoothness and comparison may depend on the terminal index. -/
structure LogAperture (F : ℝ × ℝ → ℝ) (T : ℕ → ℕ) (v τ ν A : ℝ) : Prop where
  speed : 0 < v
  duration : 0 < τ
  decay : 0 < ν
  amplitude : 0 ≤ A
  order : ∀ t, AntitoneOn (fun r => F (t, r)) (Ici 0)
  estimate : ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, (T k : ℝ) ≤ t →
    ∀ r ∈ Icc (0 : ℝ) ((k : ℝ) * (τ * v)), DifferentiableAt ℝ F (t, r) ∧
      -(A * Real.exp (-(ν * r))) ≤ fderiv ℝ F (t, r) (1, v)

variable {F : ℝ × ℝ → ℝ} {T L : ℕ → ℕ} {v τ ν A B : ℝ}

/-- Geometric errors in the table index are powers in the actual aperture. -/
theorem geometricRatio_pow (v τ ν : ℝ) (i : ℕ) :
    geometricRatio v τ ν ^ i = Real.exp (-(ν * (i * (τ * v)))) := by
  rw [geometricRatio, ← Real.exp_natCast_mul]
  congr 1
  ring

theorem LogAperture.ratio_lt_one (h : LogAperture F T v τ ν A) :
    geometricRatio v τ ν < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h.decay (mul_pos h.duration h.speed)))

/-- Monotonicity in log aperture makes the time derivative at fixed
aperture at least the derivative along the moving path. -/
theorem LogAperture.fixed_derivative (h : LogAperture F T v τ ν A) {t r : ℝ}
    (hr : 0 < r) (hd : DifferentiableAt ℝ F (t, r)) :
    fderiv ℝ F (t, r) (1, v) ≤ deriv (fun s => F (s, r)) t := by
  have ht : HasDerivAt (fun s => F (s, r)) (fderiv ℝ F (t, r) (1, 0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r))
  have ha : HasDerivAt (fun s => F (t, s)) (fderiv ℝ F (t, r) (0, 1)) r :=
    hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id' r))
  have han : derivWithin (fun s => F (t, s)) (Ici 0) r ≤ 0 := (h.order t).derivWithin_nonpos
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr), ha.deriv] at han
  rw [ht.deriv, show ((1, v) : ℝ × ℝ) = (1, 0) + v • ((0, 1) : ℝ × ℝ) by simp,
    map_add, map_smul, smul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h.speed.le han)

/-- Generate the stationary-table slope estimates from the moving estimate. -/
theorem LogAperture.slope (h : LogAperture F T v τ ν A) :
    ∀ᶠ k : ℕ in atTop, SlopeControl (logTable F v τ k) (T k) (A * geometricRatio v τ ν ^ k) := by
  filter_upwards [h.estimate, eventually_gt_atTop 0] with k hk hk0
  have hr : 0 < (k : ℝ) * (τ * v) :=
    mul_pos (Nat.cast_pos.mpr hk0) (mul_pos h.duration h.speed)
  have hreg (t : ℝ) (ht : (T k : ℝ) ≤ t) := hk t ht _ ⟨hr.le, le_rfl⟩
  constructor
  · intro t ht
    exact ((hreg t ht).1.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ((k : ℝ) * (τ * v))))).differentiableAt
  · intro t ht
    rw [geometricRatio_pow]
    exact (hreg t ht).2.trans (h.fixed_derivative hr (hreg t ht).1)

/-- One moving step. The path never crosses the logarithmic aperture
of the terminal table even for the last step. -/
theorem LogAperture.paths (h : LogAperture F T v τ ν A) :
    ∀ᶠ k : ℕ in atTop, ∀ i < k, ∀ s : ℝ, (T k : ℝ) ≤ s →
      ApertureStep (logTable F v τ) τ (geometricRatio v τ ν) A i s := by
  filter_upwards [h.estimate] with k hk
  intro i hi s hs
  let r := (i : ℝ) * (τ * v)
  let γ := fun u : ℝ => (s + u, r + u * v)
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (mul_pos h.duration h.speed).le
  have hv := h.speed
  have hreg (u : ℝ) (hu : u ∈ Icc 0 τ) :
      DifferentiableAt ℝ F (γ u) ∧ -(A * Real.exp (-(ν * (r + u * v)))) ≤
        fderiv ℝ F (γ u) (1, v) := by
    apply hk _ (hs.trans (le_add_of_nonneg_right hu.1))
    refine ⟨add_nonneg hr (mul_nonneg hu.1 hv.le), ?_⟩
    have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    change (i : ℝ) * (τ * v) + u * v ≤ (k : ℝ) * (τ * v)
    linarith only [mul_le_mul_of_nonneg_right hu.2 hv.le,
      mul_le_mul_of_nonneg_right hik (mul_pos h.duration hv).le]
  have hd (u : ℝ) (hu : u ∈ Icc 0 τ) :
      HasDerivAt (F ∘ γ) (fderiv ℝ F (γ u) (1, v)) u := by
    have hγ : HasDerivAt γ (1, v) u := by
      simpa only [one_mul, γ] using
        ((hasDerivAt_id' u).const_add s).prodMk (((hasDerivAt_id' u).mul_const v).const_add r)
    exact (hreg u hu).1.hasFDerivAt.comp_hasDerivAt u hγ
  refine ⟨F ∘ γ, ?_, ?_, (fun u hu => (hd u hu).continuousAt.continuousWithinAt),
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt), ?_⟩
  · simp [γ, r, logTable]
  · simp [γ, r, logTable, add_mul]
  · intro u hu
    rw [(hd u (Ioo_subset_Icc_self hu)).deriv, geometricRatio_pow]
    refine le_trans ?_ (hreg u (Ioo_subset_Icc_self hu)).2
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_pos hu.1 hv).le) h.decay.le))) h.amplitude)

/-- A geometric family of stationary and moving estimates from one
directional inequality in logarithmic coordinates. -/
theorem LogAperture.control (h : LogAperture F T v τ ν A)
    (hfit : ∀ᶠ k : ℕ in atTop, (k : ℝ) * τ + 2 ≤ L k)
    (hL : ∀ᶠ k in atTop, (L k : ℝ) ≤ B * ((k : ℝ) + 1)) :
    PotentialControl (logTable F v τ) T L (fun i => A * geometricRatio v τ ν ^ i) ∧
    ApertureControl (logTable F v τ) T L (fun k => (k : ℝ) * τ)
      (fun i => A * τ / (1 - geometricRatio v τ ν) * geometricRatio v τ ν ^ i) := by
  have hq : 0 ≤ geometricRatio v τ ν := (Real.exp_pos _).le
  constructor
  · refine potential_control_of_geometric hq h.ratio_lt_one h.amplitude ?_ hL h.slope
    filter_upwards [hfit] with k hk
    exact Nat.cast_pos.mp (lt_of_lt_of_le
      (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) h.duration.le) (by norm_num)) hk)
  · refine aperture_control_of_paths h.duration hq h.ratio_lt_one h.amplitude hfit ?_ h.paths
    refine Eventually.of_forall fun k i _ s _ => ?_
    have htv := (mul_pos h.duration h.speed).le
    exact h.order s (mul_nonneg (Nat.cast_nonneg i) htv)
      (mul_nonneg (Nat.cast_nonneg (i + 1)) htv)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) htv)

end UniqueCFT.Selection
end
