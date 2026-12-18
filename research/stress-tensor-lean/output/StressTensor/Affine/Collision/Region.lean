module

public import StressTensor.Affine.Collision.Cell
public import StressTensor.Affine.Posterior.Spread
public import StressTensor.Affine.Posterior.Weighted
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control of the dose on a union of spread cells intersected with an
arbitrary measurable set. Even a window smaller than one cell is covered
by a test at lattice radius one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory

variable {D : Finset Site} {s : ℕ} {ν : CriticalState} {o : Site} {b : Site → ℝ}
    {l Q W a dmax : ℝ} {S : Set (Spread.Space D s)}

/-- Either the window has the full patch width, or the location set
is confined to one of the smaller dyadic balls. -/
def Region (l W a : ℝ) (S : Set (Spread.Space D s)) : Prop :=
  a = l ∨ ∃ z, S ⊆ Metric.closedBall z (W * a)

namespace GridData

variable (m : Spread.Data ν D b s o l Q)

theorem restricted (hS : MeasurableSet S) (i : Site) :
    cellWeight (m.μ.restrict S) (Spread.site D s) i ≤
      cellWeight m.μ (Spread.site D s) i := by
  rw [cellWeight, cellWeight, measureReal_restrict_apply' hS]
  exact measureReal_mono Set.inter_subset_left

theorem magnetic (hS : MeasurableSet S) (hd : 0 < dmax) (hs : 1 ≤ (s : ℝ))
    (hb : ∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) (i : Site) :
    cellWeight (m.μ.restrict S) (Spread.site D s) i * unit ν s ^ 2 ≤
      dmax / varianceScale ν s := by
  refine (mul_le_mul_of_nonneg_right (restricted m hS i) (sq_nonneg _)).trans ?_
  rw [cellWeight, m.mass]
  split
  · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (unit_pos ν s).ne')]
    exact hb i
  rw [zero_mul]
  exact div_nonneg hd.le (varianceScale_pos ν (zero_lt_one.trans_le hs)).le

theorem region_volume (hW : 1 ≤ W) (hQ : 1 ≤ Q) (ha : 0 < a)
    (h : Region l W a S) (i : Site) :
    cellWeight (m.μ.restrict S) (Spread.site D s) i ≤ (Q * (W * a) ^ (3 / 2 : ℝ)) ^ 2 := by
  have hp := zero_lt_one.trans_le hW
  have hq := zero_lt_one.trans_le hQ
  refine (measureReal_mono (μ := m.μ.restrict S)
    (Set.subset_univ {x | Spread.site D s x = i})).trans ?_
  rw [measureReal_restrict_apply_univ]
  rcases h with rfl | ⟨z, hz⟩
  · refine ((measureReal_mono (Set.subset_univ _)).trans m.total).trans ?_
    have he := le_mul_of_one_le_left ha.le hW
    gcongr
  exact (measureReal_mono hz).trans (m.ball z _ (by positivity))

theorem active (hS : MeasurableSet S) {i : Site}
    (hi : cellWeight (m.μ.restrict S) (Spread.site D s) i ≠ 0) :
    (latticeRadius (i - o) : ℝ) ≤ l * s ∧ ∃ x ∈ S, Spread.site D s x = i := by
  have hp := (lt_of_le_of_ne (cellWeight_nonneg _ _ _) (Ne.symm hi)).trans_le
    (restricted m hS i)
  rw [cellWeight, m.mass] at hp
  split at hp
  next h =>
    rw [cellWeight, measureReal_restrict_apply' hS] at hi
    obtain ⟨x, he, hx⟩ := nonempty_of_measureReal_ne_zero hi
    exact ⟨h.2, x, hx, he⟩
  exact (lt_irrefl _ hp).elim

theorem region_support (hW : 1 ≤ W) (hS : MeasurableSet S) (h : Region l W a S)
    (q : ℝ) :
    ∃ x : Site, ∀ i, extra ν (m.μ.restrict S) q i ≠ 0 →
      (latticeRadius (i - x) : ℝ) ≤ (W + 2) * max 1 (a * s) := by
  have hp := zero_lt_one.trans_le hW
  have hk : 1 ≤ max 1 (a * s) := le_max_left _ _
  have hv : a * s ≤ max 1 (a * s) := le_max_right _ _
  have ha (i : Site) (hi : extra ν (m.μ.restrict S) q i ≠ 0) :=
    active m hS (i := i) (fun hz => hi (by simp [extra, hz]))
  rcases h with rfl | ⟨z, hz⟩
  · refine ⟨o, fun i hi => ?_⟩
    exact ((ha i hi).1.trans hv).trans (le_mul_of_one_le_left (zero_le_one.trans hk)
      (by linarith))
  refine ⟨Spread.site D s z, fun i hi => ?_⟩
  obtain ⟨x, hx, he⟩ := (ha i hi).2
  rw [← he]
  have hb := Metric.mem_closedBall.mp (hz hx)
  rw [dist_comm] at hb
  linarith [m.upper z x, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg s (α := ℝ)),
    mul_le_mul_of_nonneg_left hv hp.le]

end GridData
end StressTensor.Affine.Collision
end
