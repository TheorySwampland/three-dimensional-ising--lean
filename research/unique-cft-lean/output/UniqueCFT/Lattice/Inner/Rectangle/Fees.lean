module

public import UniqueCFT.Lattice.Inner.Rectangle.Fee
import Mathlib.Tactic.NormNum

/-! The ten fixed rectangle estimates all hold on the same sufficiently
large finite volume, with the observation frame held fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Filter

variable {s C d₀ : ℝ}

theorem fees (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C)
    (hs : 0 < s) (hd : d₀ ≤ s) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, Fees (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
      (position ω) s (C * 10003) := by
  have h₁ := charge h hC hs hd ω true true (-30) 30 (-986) 986 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := eventually_all.mpr fun i : Bool =>
    charge h hC hs hd ω i true 29 5001 (-985) 985 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h₃ := eventually_all.mpr fun i : Bool => eventually_all.mpr fun j : Bool =>
    charge h hC hs hd ω i j 30 5000 982 984 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h₄ := eventually_all.mpr fun i : Bool =>
    charge h hC hs hd ω i true 30 5000 (-982) 982 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h₅ := charge h hC hs hd ω true true (-5001) 5001 980 1000 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with n a b c d e
  exact ⟨a,b,c,d,e⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
