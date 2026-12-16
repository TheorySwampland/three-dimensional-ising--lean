module

public import UniqueCFT.Lattice.Fusion.Leg.Read
public import UniqueCFT.Lattice.Fusion.Leg.Bounds
public import UniqueCFT.Lattice.Fusion.Leg.Box
public import UniqueCFT.Lattice.Fusion.GhostBound
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary two-point sums against nonnegative magnetic probes in a
free finite box. Only sites in the support of each dose are compared. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ} {f g : RealTest}


theorem vertex_corr_le (ν : CriticalState) (x y : ↥(box L)) :
    (Grid.graph (box L)).corr Finset.univ x y ≤ spinCorrelation ν (y.val - x.val) := by
  have he (u : ↥(box L)) : atSite L u.val = u := Subtype.ext (atSite_val u.property)
  simpa only [he] using atSite_corr_le ν x.property y.property

theorem boxDose_near (p : NormalizationTest) (hf : Mixing.WindowTest 2 3 f)
    (hn : 0 < n) {x : ↥(box L)} (hx : boxDose ν p n f L x ≠ 0) :
    latticeRadius x.val ≤ 3*n := by
  exact_mod_cast (dose_on ν p hf hn hx).2.le

theorem boxDose_far (p : NormalizationTest) (hg : Mixing.WindowTest (1/2) 1 g)
    (hm : 0 < m) {x : ↥(box L)} (hx : boxDose ν p m g L x ≠ 0) :
    m ≤ 2 * latticeRadius x.val := by
  have ht : (1/2:ℝ) * (m : ℝ) < (latticeRadius x.val : ℝ) :=
    (dose_on ν p hg hm hx).1
  exact_mod_cast (show (m : ℝ) ≤ 2 * (latticeRadius x.val : ℝ) by linarith)

private theorem weighted {V : Type} [Fintype V] {h t : V → ℝ}
    {c B : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ B) (hs : ∑ x, h x ≤ c)
    (ht : ∀ x, h x ≠ 0 → t x ≤ B) : ∑ x, h x * t x ≤ c * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hb)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : h x = 0
  · rw [hx, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (ht x hx) (hh x)

theorem LegBounds.inner_row (l : LegBounds ν n m D N C ε)
    (p : NormalizationTest) (hf : Mixing.WindowTest 2 3 f) (he : ε ≤ 1)
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    Real.sqrt (density ν n) * (∑ x, boxDose ν p n f L x *
      (Grid.graph (box L)).corr Finset.univ (atSite L z) x) ≤
      2 * C * spinCorrelation ν z := by
  have hz' := spin_pos ν z
  have ha := Real.sqrt_pos.mpr (density_pos ν l.inner_pos)
  refine le_trans (mul_le_mul_of_nonneg_left
    (weighted (boxDose_nonneg ν p hf n L) (show 0 ≤ 2 * spinCorrelation ν z by positivity)
      hs ?_) ha.le) ?_
  rotate_left
  · rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
    exact le_of_eq (by ring)
  intro x hx
  refine (vertex_corr_le ν _ _).trans ?_
  rw [atSite_val hzL, spin_swap]
  refine (div_le_iff₀ hz').mp ?_
  have hb := le_trans (le_abs_self _) (l.start i z hz x.val (boxDose_near p hf l.inner_pos hx))
  linarith only [hb, he]

theorem outer_row (p : NormalizationTest) (hg : Mixing.WindowTest (1/2) 1 g)
    (hm : 0 < m) (hc : 1 ≤ C)
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (x : ↥(box L))
    (hb : ∀ v : Site, m ≤ 2*latticeRadius v → spinCorrelation ν (v-x.val) / density ν m ≤ C) :
    (∑ y, boxDose ν p m g L y * (Grid.graph (box L)).corr Finset.univ x y) ≤
      C^2 * Real.sqrt (density ν m) := by
  have hp := density_pos ν hm
  have hd := Real.sqrt_pos.mpr hp
  have hc' := zero_lt_one.trans_le hc
  refine le_trans (weighted (boxDose_nonneg ν p hg m L) (show 0 ≤ C * density ν m by positivity)
    ht ?_) ?_
  rotate_left
  · apply le_of_eq
    calc
      _ = C / Real.sqrt (density ν m) * (C * (Real.sqrt (density ν m))^2) := by
        rw [Real.sq_sqrt hp.le]
      _ = C^2 * Real.sqrt (density ν m) := by rw [sq (Real.sqrt _), ← mul_assoc, ← mul_assoc,
        mul_right_comm _ C, div_mul_cancel₀ _ hd.ne', sq]
  intro y hy
  exact (vertex_corr_le ν _ _).trans
    ((div_le_iff₀ hp).mp (hb y.val (boxDose_far p hg hm hy)))

end UniqueCFT.Fusion
end
