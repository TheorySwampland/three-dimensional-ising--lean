module

public import UniqueCFT.Lattice.SignedPivot.Potential
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bounds uniform in the outer box. An excursion through a ghost
adds an error controlled by the correlation height on the first shell
relative to the inner density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ} {f g : RealTest}


theorem paid_product {a z w x y K : ℝ} (ha : 0 < a) (hz : 0 < z) (hw : 0 < w)
    (hy : 0 ≤ y) (hc : 0 ≤ K) (hx : a*x/z ≤ K) (hy' : a*y/w ≤ K)
    (he : z / a^2 ≤ ε) : x*y/w ≤ K^2 * ε := by
  have hh : a*x/z * (a*y/w) ≤ K^2 := by
    rw [sq]
    exact mul_le_mul hx hy' (by positivity) hc
  calc
    x*y/w = a*x/z * (a*y/w) * (z/a^2) := by field_simp
    _ ≤ K^2 * ε := mul_le_mul hh he (by positivity) (sq_nonneg K)

theorem LegBounds.middle (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (he : ε ≤ 1) {L : ℕ}
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L)
    (j : Fin N) (w : Site) (hw : w ∈ evenShell (shellRadius n D j)) (hwL : w ∈ box L) :
    (ghost (Grid.graph (box L)) (boxDose ν p n f L) (boxDose ν p m g L)
      (boxDose_nonneg ν p hf n L) (boxDose_nonneg ν p hg m L)).corr Finset.univ
      (.inl (atSite L z)) (.inl (atSite L w)) / spinCorrelation ν w ≤
      spinCorrelation ν (w-z) / spinCorrelation ν w + (10*C^3)^2 * ε := by
  have hz' := spin_pos ν z
  have hw' := spin_pos ν w
  have ha := density_pos ν l.inner_pos
  have hc' := zero_lt_one.trans_le hc
  have hs' := boxDose_nonneg ν p hf n L
  have ht' := boxDose_nonneg ν p hg m L
  have h := ghost_pair (Grid.graph (box L)) _ _ hs' ht' (atSite L z) (atSite L w)
  refine (div_le_div_of_nonneg_right h hw'.le).trans ?_
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_right (atSite_corr_le ν hzL hwL) hw'.le)
    (paid_product (Real.sqrt_pos.mpr ha) hz' hw' ?_ (by positivity)
      (l.potential p hf hg hc he hs ht i z hz hzL)
      (l.potential p hf hg hc he hs ht j w hw hwL) ?_)
  · exact ((ghost _ _ _ hs' ht').corr_nonneg _ _ _).trans
      (ghost_leg (Grid.graph (box L)) _ _ hs' ht' (atSite L w) false)
  rw [Real.sq_sqrt ha.le]
  exact l.inner i z hz

end UniqueCFT.Fusion
end
