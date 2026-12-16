module

public import UniqueCFT.Lattice.Fusion.Leg.EvenShell
public import IsingI.BoxHit.Definition

/-! Normalized ordinary two-point factors at each possible visit. The
same shell family works for all choices of the inner and outer sources. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density)

/-- In these inequalities the starting site is inside radius 3n, the
terminal site is outside radius m/2, and all intermediate sites have even
coordinates. The constant is chosen before the precision and the number
of shells. -/
structure LegBounds (ν : CriticalState) (n m D N : ℕ) (C ε : ℝ) : Prop where
  inner_pos : 0 < n
  outer_pos : 0 < m
  shrink : density ν m / density ν n ≤ ε^2
  nonempty (i : Fin N) : (evenShell (shellRadius n D i)).Nonempty
  short_zero (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
    0 < latticeRadius z
  short (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
    (latticeRadius z : ℝ) ≤ ε * m
  start (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
      (u : Site) (hu : latticeRadius u ≤ 3*n) :
    |spinCorrelation ν (z-u) / spinCorrelation ν z - 1| ≤ ε
  finish (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
      (u : Site) (hu : latticeRadius u ≤ 3*n) (v : Site) (hv : m ≤ 2*latticeRadius v) :
    |spinCorrelation ν (v-z) / density ν m - spinCorrelation ν (v-u) / density ν m| ≤ ε
  inner (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
    spinCorrelation ν z / density ν n ≤ ε
  outer (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
    density ν m / spinCorrelation ν z ≤ ε
  far (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
    Real.sqrt (density ν n) * Real.sqrt (density ν m) / spinCorrelation ν z ≤ ε
  forward (i j : Fin N) (hij : i < j) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
      (w : Site) (hw : w ∈ evenShell (shellRadius n D j)) :
    spinCorrelation ν (w-z) / spinCorrelation ν w ≤ 1 + ε
  reverse (i j : Fin N) (hij : i < j) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
      (w : Site) (hw : w ∈ evenShell (shellRadius n D j)) :
    spinCorrelation ν (z-w) / spinCorrelation ν z ≤ ε
  same (i : Fin N) :
    (∑ z ∈ evenShell (shellRadius n D i), ∑ w ∈ evenShell (shellRadius n D i),
      spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * ((evenShell (shellRadius n D i)).card : ℝ)^2
  pair (u : Site) (hu : latticeRadius u ≤ 3*n) (v : Site) (hv : m ≤ 2*latticeRadius v) :
    spinCorrelation ν (v-u) / density ν m ≤ C
  zero (v : Site) (hv : m ≤ 2*latticeRadius v) :
    spinCorrelation ν v / density ν m ≤ C
  endBound (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i))
      (v : Site) (hv : m ≤ 2*latticeRadius v) :
    spinCorrelation ν (v-z) / density ν m ≤ C

end UniqueCFT.Fusion
end
