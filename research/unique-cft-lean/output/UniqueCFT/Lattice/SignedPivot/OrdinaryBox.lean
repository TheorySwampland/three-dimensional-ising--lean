module

public import UniqueCFT.Lattice.Fusion.Leg.Bounds
public import UniqueCFT.Lattice.Fusion.Leg.Box
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.Linarith

/-! Finite-box correlations recover the ordinary near and far legs
uniformly on every fixed finite list of shell sites and sources. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ}


def freePair (L : ℕ) (x y : Site) :=
  (Grid.graph (box L)).corr Finset.univ (atSite L x) (atSite L y)

theorem freePair_nonneg (L : ℕ) (x y : Site) : 0 ≤ freePair L x y :=
  (Grid.graph (box L)).corr_nonneg _ _ _

theorem freePair_le (ν : CriticalState) {x y : Site} (hx : x ∈ box L) (hy : y ∈ box L) :
    freePair L x y ≤ spinCorrelation ν (y-x) := atSite_corr_le ν hx hy

theorem eventually_lower (ν : CriticalState) (x y : Site) (d : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, spinCorrelation ν (y-x) / d - ε ≤ freePair L x y / d :=
  ((tendsto_atSite_corr ν x y).div_const d).eventually_const_le (sub_lt_self _ he)

structure ReferenceBox (ν : CriticalState) (n m D N L : ℕ) (ε : ℝ) : Prop where
  contains (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) : z ∈ box L
  start (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
    (u : Site) (hu : latticeRadius u ≤ 3*n) :
    1-2*ε ≤ freePair L u z / spinCorrelation ν z
  finish (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
    (v : Site) (hv : v ∈ box m) :
    spinCorrelation ν (v-z) / density ν m - ε ≤ freePair L z v / density ν m

theorem LegBounds.referenceBox (l : LegBounds ν n m D N C ε) (he : 0 < ε) :
    ∀ᶠ L in atTop, ReferenceBox ν n m D N L ε := by
  have h : ∀ᶠ L in atTop, ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
      z ∈ box L ∧ (∀ u ∈ box (3*n), 1-2*ε ≤ freePair L u z / spinCorrelation ν z) ∧
      (∀ v ∈ box m, spinCorrelation ν (v-z) / density ν m - ε ≤ freePair L z v / density ν m) := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finset _).mpr
    intro z hz
    refine (eventually_atSite z).and (Eventually.and ?_ ?_)
    · apply (eventually_all_finset _).mpr
      intro u hu
      have ht := (abs_le.mp (l.start i z hz u (mem_box_iff_latticeRadius_le.mp hu))).1
      filter_upwards [eventually_lower ν u z (spinCorrelation ν z) he] with L hL
      linarith only [ht,hL]
    apply (eventually_all_finset _).mpr
    exact fun v _ => eventually_lower ν z v (density ν m) he
  exact h.mono fun _ hL =>
    ⟨fun i z hz => (hL i z hz).1,
      fun i z hz u hu => (hL i z hz).2.1 u (mem_box_iff_latticeRadius_le.mpr hu),
      fun i z hz => (hL i z hz).2.2⟩

end UniqueCFT.Fusion
end
