module

public import UniqueCFT.Lattice.Inner.Polygon.EndpointBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the radial polygon comparison to the endpoint budget.
The square contribution uses a single finite enlargement by 4/3, so
the comparison need not differentiate the square in both directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

/-- Perimeter-subtracted entropy of a polygon in logarithmic time. -/
def roundedReading (ν : CriticalState) (n : ℕ) (u s : ℝ) :=
  polygonCost (planeEntropy ν) n (u * exp s) (exp s)

/-- Absolute deviation from the square with the same two radii. -/
def squareDeviation (ν : CriticalState) (n : ℕ) (u s : ℝ) :=
  |roundedReading ν n u s - roundedReading ν 2 u s|

/-- Smoothed radial comparison at common inradius. -/
def RadialBudget (ν : CriticalState) (α p γ K : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → 256 ≤ n → ∀ u : ℝ, 8 ≤ u → ∀ t,
    Weighted α (squareDeviation ν n u) t ∧
    smooth α (squareDeviation ν n u) t ≤ K * (u^α * (n:ℝ)^γ) *
      (1 + polygonMoment ν α γ t + baseReading ν α p t)

/-- One-sided square increment. A measurable envelope suffices. -/
def SquareBudget (ν : CriticalState) (α K : ℝ) : Prop :=
  ∀ u : ℝ, 8 ≤ u → ∃ Y : ℝ → ℝ,
    (∀ s, max (roundedReading ν 2 (4/3*u) s - roundedReading ν 2 u s) 0 ≤ Y s) ∧
    ∀ t, Weighted α Y t ∧ smooth α Y t ≤ K * u^α * (1 + armReading ν α 1 t)

variable {ν : CriticalState} {n n₀ : ℕ} {α p γ K H u v w t : ℝ}

namespace PolygonLabel

theorem comparison (ν : CriticalState) (n : ℕ) (v s : ℝ)
    {y : ℝ} (h : max (roundedReading ν 2 (4/3*(n*v*lo)) s -
      roundedReading ν 2 (n*v*lo) s) 0 ≤ y) :
    max (endpointChange ν n v (exp s)) 0 ≤
      squareDeviation ν n (n*v*hi) s + squareDeviation ν n (n*v*lo) s + y := by
  rw [show 4/3*((n:ℝ)*v*lo) = (n:ℝ)*v*hi by unfold lo hi; ring] at h
  change max (roundedReading ν n (n*v*hi) s - roundedReading ν n (n*v*lo) s) 0 ≤ _
  unfold squareDeviation
  have h₁ := le_abs_self (roundedReading ν n (n*v*hi) s - roundedReading ν 2 (n*v*hi) s)
  have h₂ := neg_le_abs (roundedReading ν n (n*v*lo) s - roundedReading ν 2 (n*v*lo) s)
  refine max_le ?_ (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (max_le_iff.mp h).2)
  linarith only [(max_le_iff.mp h).1,h₁,h₂]

theorem square_shift (ν : CriticalState) (hα : 0 < α)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hH : 0 ≤ H)
    (hn : 1 ≤ (n:ℝ)) (hu : 0 ≤ u) (hw : u ≤ w) (p t : ℝ) :
    H * u^α * (1 + armReading ν α 1 t) ≤ H * (w^α * (n:ℝ)^γ) *
      (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
  have hm := (rpow_le_rpow hu hw hα.le).trans
    (le_mul_of_one_le_right (rpow_nonneg (hu.trans hw) _) (one_le_rpow hn hγ.le))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm hH)
    ((add_le_add_right (armReading_one_le_moment ν hα hγ hγ' t) 1).trans
      (le_add_of_nonneg_right (baseReading_nonneg ν hα p t)))
    (add_nonneg zero_le_one (unit_reading_nonneg ν hα t))
    (mul_nonneg hH ((rpow_nonneg hu _).trans hm))

end PolygonLabel

open PolygonLabel

theorem RadialBudget.endpoint (h : RadialBudget ν α p γ K n₀) (hs : SquareBudget ν α H)
    (hα : 0 < α) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    EndpointBudget ν α p γ (K+K+H) n₀ := by
  intro v hv n hN hn hl
  let U := (n:ℝ)*v
  have hu : 128 ≤ U := scale_large hn hv.1 hl
  have hup : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 128).trans hu
  have ho : 8 ≤ U*lo := by unfold lo; linarith only [hu]
  have hi' : 8 ≤ U*hi := by unfold hi; linarith only [hu]
  obtain ⟨Y,hY,hy⟩ := hs (U*lo) ho
  refine ⟨fun s => squareDeviation ν n (U*hi) s + squareDeviation ν n (U*lo) s + Y s,
    fun s => comparison ν n v s (hY s), fun t => ?_⟩
  have he (x : ℝ) (hx : 8 ≤ U*x) (hx' : x ≤ 1) :
      Weighted α (squareDeviation ν n (U*x)) t ∧
      smooth α (squareDeviation ν n (U*x)) t ≤ K * (U^α * (n:ℝ)^γ) *
        (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
    obtain ⟨ha,hb⟩ := h n hN hn (U*x) hx t
    refine ⟨ha,hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rpow_le_rpow ((by norm_num : (0:ℝ) ≤ 8).trans hx)
        (mul_le_of_le_one_right hup hx') hα.le) (rpow_nonneg (Nat.cast_nonneg n) γ)) hK) ?_)⟩
    exact add_nonneg (add_nonneg zero_le_one (polygonMoment_nonneg ν hα hγ t))
      (baseReading_nonneg ν hα p t)
  obtain ⟨h₁,hu₁⟩ := he hi hi' (by norm_num [hi])
  obtain ⟨h₂,hu₂⟩ := he lo ho (by norm_num [lo])
  obtain ⟨h₃,hu₃⟩ := hy t
  have hu₄ := hu₃.trans (square_shift ν hα hγ hγ' hH
    (by exact_mod_cast (by omega : 1 ≤ n) : 1 ≤ (n:ℝ)) ((by norm_num : (0:ℝ) ≤ 8).trans ho)
    (mul_le_of_le_one_right hup (by norm_num [lo])) p t)
  unfold Weighted at h₁ h₂ h₃
  constructor
  · unfold Weighted
    simp only [mul_add]
    exact (h₁.add h₂).add h₃
  · unfold smooth
    simp only [mul_add]
    have hj := h₁.add h₂
    simp only [Pi.add_def] at hj
    rw [integral_add hj h₃,integral_add h₁ h₂]
    refine (add_le_add (add_le_add hu₁ hu₂) hu₄).trans_eq ?_
    unfold U
    ring


end UniqueCFT.Selection.FiniteArm
end
