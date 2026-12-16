module

public import UniqueCFT.Lattice.Inner.Polygon.Smoothed
public import UniqueCFT.Selection.Inner.Polygon.Absorb
import Mathlib.Tactic.Linarith

/-! A one-sided finite increment estimate on two rounded polygons
implies the derivative budget, with the explicit gain in the order.
No differentiability of an individual infinite label sample is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open PolygonLabel

/-- Positive endpoint changes admit an integrable majorant after the
common shift. The coefficient records the cost of the shift by log n v. -/
def EndpointBudget (ν : CriticalState) (α p γ E : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, n₀ ≤ n → 256 ≤ n → v ^ (-(8:ℝ)) ≤ (n:ℝ) →
    ∃ Y : ℝ → ℝ, (∀ s, max (endpointChange ν n v (exp s)) 0 ≤ Y s) ∧
      ∀ t, Weighted α Y t ∧ smooth α Y t ≤
        E * (((n:ℝ) * v)^α * (n:ℝ)^γ) * (1 + polygonMoment ν α γ t + baseReading ν α p t)

variable {ν : CriticalState} {μ : PolygonLabels} {n₀ n₁ : ℕ}
    {α p γ E D K A ρ C η : ℝ}

theorem EndpointBudget.derivative (he : EndpointBudget ν α p γ E n₀)
    (hα : α ∈ Ioc 0 (1/8)) (hγ : γ ∈ Ioc 0 (1/4)) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hd : ∀ s, pairLog (planeEntropy ν) s ≤ D)
    (hK : 16 * (E + D) ≤ K) (hn : n₀ ≤ n₁) :
    DerivativeBudget ν uniform α p γ K n₁ := by
  intro v hv n hN hn' hl t m
  obtain ⟨Y,hY,hy⟩ := he v hv n (hn.trans hN) hn' hl
  obtain ⟨hi,hu⟩ := hy t
  obtain ⟨hj,hv'⟩ := smoothed_charge hd hn' hv.1 hl hα.1 hi hY
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq := mul_pos (zero_lt_one.trans_le hp) hv.1
  have hz : 1 ≤ 1 + polygonMoment ν α γ t + baseReading ν α p t :=
    (le_add_of_nonneg_right (polygonMoment_nonneg ν hα.1 hγ.1 t)).trans
      (le_add_of_nonneg_right (baseReading_nonneg ν hα.1 p t))
  refine ⟨hj, le_of_mul_le_mul_left (hv'.trans ?_) hq⟩
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 16)) _).trans ?_
  refine (absorb hp hv.1 hl ⟨hα.1.le,hα.2⟩ ⟨hγ.1.le,hγ.2⟩ hE hD hz).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (rpow_nonneg (Nat.cast_nonneg _) _))
      (zero_le_one.trans hz)) hq.le

theorem unit_reading_nonneg (ν : CriticalState) (hα : 0 < α) (t : ℝ) :
    0 ≤ armReading ν α 1 t := by
  rw [armReading_eq ν hα zero_le_one, div_one]
  exact setIntegral_nonneg measurableSet_Ioc fun _ hs => residualMean_nonneg ν hα unitTest hs.1.le t

theorem SeamBudget.mono (hs : SeamBudget ν μ α A E ρ n₀)
    (hα : 0 < α) (hK : E ≤ K) (hn : n₀ ≤ n₁) : SeamBudget ν μ α A K ρ n₁ := by
  intro v hv n hN hn' hl T t
  obtain ⟨hi,hb⟩ := hs v hv n (hn.trans hN) hn' hl t
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (rpow_nonneg (Nat.cast_nonneg _) _))
    (add_nonneg zero_le_one (unit_reading_nonneg ν hα t)))⟩

theorem EndpointBudget.bounds (he : EndpointBudget ν α p γ E n₀)
    (hs : SeamBudget ν uniform α A K ρ n₁) (hr : PolygonRange α p γ A K ρ)
    (hE : 0 ≤ E) (hα : α ≤ 1/8) (hγ : γ ≤ 1/4)
    (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  obtain ⟨D,hD,hd⟩ := planePairLog_bounds ν
  have hm := he.derivative ⟨hr.time,hα⟩ ⟨hr.moment,hγ⟩ hE hD.le
    (fun s => (hd s).2) (le_max_left _ K) (le_max_left _ n₁)
  exact hm.bounds (hs.mono hr.time (le_max_right _ K) (le_max_right _ n₁))
    { hr with constant := hr.constant.trans (le_max_right _ K) } hρ hc


end UniqueCFT.Selection.FiniteArm
end
