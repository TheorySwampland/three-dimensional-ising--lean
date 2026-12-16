module

public import UniqueCFT.Analysis.Repair.Radius
public import UniqueCFT.Selection.Loop.Repair.Tight
public import UniqueCFT.Selection.Loop.RepairCost
public import UniqueCFT.Selection.Loop.Splice.Mean
import Mathlib.Tactic.Linarith

/-! Contact cost in the two physical radius variables. The selected
repair chart has the same body as the explicit four-arc region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Real UniqueCFT.Geometry Entropy Sweep
open scoped ENNReal Classical

def window : Set (ℝ × ℝ) := Icc (23/8:ℝ) (25/8) ×ˢ Icc (11/12:ℝ) (13/12)

theorem measurable_window : MeasurableSet window := measurableSet_Icc.prod measurableSet_Icc

theorem radii {x s : ℝ} (h : (x,s) ∈ window) :
    x-2*s ∈ Icc (17/24:ℝ) (31/24) ∧ s ∈ Icc (11/12:ℝ) (13/12) := by
  have ht : x ∈ Icc (23/8:ℝ) (25/8) ∧ s ∈ Icc (11/12:ℝ) (13/12) := h
  exact ⟨⟨by linarith only [ht.1.1,ht.2.2],by linarith only [ht.1.2,ht.2.1]⟩,ht.2⟩

def charge (S : Finset Site → ℝ) (N a β x s : ℝ) : ℝ≥0∞ :=
  if (x,s) ∈ window then
    ENNReal.ofReal (Repair.lowerLoss S (FourArc.region (N*(x-2*s)) (N*s) a) N (x-2*s) s a β)
  else 0

def slice (S : Finset Site → ℝ) (N a β T : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc (2:ℝ) 4 ∩ {r | T-r ∈ Icc 2 4},
    charge S N a β (RepairRadius.outer (1-cos (3*β)) (T-r) r) (RepairRadius.small r)

theorem charge_eq (S : Finset Site → ℝ) {N a x s : ℝ} (hN : 0 < N)
    (ha : FourArc.Tiny a) (β : ℝ) (h : (x,s) ∈ window) :
    let hR : 0 < x-2*s := lt_of_lt_of_le (by norm_num) (radii h).1.1
    let hs : 0 < s := lt_of_lt_of_le (by norm_num) (radii h).2.1
    let g := Repair.chart (mul_pos hN hR) (mul_pos hN hs) ha
    charge S N a β x s = ENNReal.ofReal (Repair.lowerLoss S g.body N (x-2*s) s a β) := by
  dsimp only
  rw [charge,ite_eq_left h,(Repair.patch_chart _ _ _).body_eq]

end UniqueCFT.Selection.Loop.Lower
end
