module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Contact.Peak
public import IsingI.BoxHit.Definition

/-! Interfaces for the one-layer contact comparison in a general
zero-field network containing a complete ordinary window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI.BoxHit

universe u

/-- The normalization for volume in a three-dimensional box, expressed
in the susceptibility convention. -/
def volumeScale (ν : CriticalState) (s : ℕ) : ℝ :=
  (s : ℝ)^3 * Real.sqrt (density ν s)

/-- A positive leg can be controlled by a common upper bound for the
unperturbed two-point function in the buffer. -/
def LegBound (ν : CriticalState) (K : ℕ) (C : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (J : V → V → ℝ), (∀ i j, 0 ≤ J i j) →
    ∀ (a : Site → V) (o : Site) (s : ℕ) (x : V), 0 < s →
    Intact J a o (K * s) → Outside a o (K * s) x →
    ∀ h : V → ℝ, 0 ≤ h → Supported a o s h →
    ∀ M : ℝ, 0 ≤ M → (∀ i, latticeRadius (i - o) ≤ K * s → correlation J 0 x (a i) ≤ M) →
      mean J h x ≤ C / Real.sqrt (density ν s) * M

/-- The positive leg is bounded by the unperturbed two-point mass on a
fixed larger even cube, divided by the typical cluster volume. -/
def MeanBound (ν : CriticalState) (K D : ℕ) (C : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (J : V → V → ℝ), (∀ i j, 0 ≤ J i j) →
    ∀ (a : Site → V) (o : Site) (s : ℕ) (x : V), 0 < s →
    Intact J a o (K * s) → Outside a o (K * s) x →
    ∀ h : V → ℝ, 0 ≤ h → Supported a o s h →
      mean J h x ≤ C / volumeScale ν s *
        (∑ i ∈ evenCube o (3 * (D * s)), correlation J 0 x (a i))

end UniqueCFT.Contact
end
