module

public import UniqueCFT.Geometry.Sector.Level.Notch
import Mathlib.Tactic.Linarith

/-!
# Filling finitely many shrinking angular gaps

A single continuous minorant handles an entire tail of the sequence.
No continuity in the angular coordinate is needed beyond the band
hypothesis for the moving profiles.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Wedge Set Filter
open scoped Topology

theorem fill {H : Profile → ℝ} {c d : ℝ} {F : ℕ → Profile} {ε : ℕ → ℝ}
    (h : OutwardCost H c d) (Z : Finset ℝ) (hcd : c ≤ d)
    (hB : ∀ n, Band c d (F n)) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    Tendsto (fun n => H (F n)) atTop (𝓝 (H (fun _ => d))) := by
  obtain ⟨a,ha⟩ := Z.finite_toSet.bddAbove
  have hz : ∀ z ∈ Z, z < a+1 := fun z hz => (ha hz).trans_lt (lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨r,G,hr,hc,hb,_,hg,hcost⟩ := h.finite hcd Z hz hη
  filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
  have hm : G ≤ F n := by
    intro y
    by_cases hy : ∀ z ∈ Z, ε n ≤ |y-z|
    · rw [hF n y hy]
      exact (hb y).2
    push Not at hy
    obtain ⟨z,hz,hy⟩ := hy
    rw [hg z hz y (hy.le.trans hn.le)]
    exact ((hB n).bounds y).1
  have hu := h.mono ⟨hc.upperSemicontinuous,hb⟩ (hB n) hm
  have hl : H (const d) ≤ H (F n) := h.mono (hB n)
    ⟨upperSemicontinuous_const,fun _ => ⟨hcd,le_rfl⟩⟩ (fun y => ((hB n).bounds y).2)
  change dist (H (F n)) (H (const d)) < η
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu,hcost]

end UniqueCFT.Geometry.Sector.Level
end
