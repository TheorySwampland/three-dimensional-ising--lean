module

public import IsingI.Harnack.Basic
public import IsingI.Interior.Definition

/-! Local comparison on the original domain, before and after wiring boxes. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open BoxHit

/-- Magnetization induced at a site by the box of a prescribed center and radius. -/
abbrev Magnetization := Finset Site → Site → ℕ → Site → ℝ

/-- Correlation of two independently wired boxes of equal radius. -/
abbrev Pairing := Finset Site → Site → Site → ℕ → ℝ

/-- A shell chosen in a prescribed range, uniformly over the ordinary
finite domains under consideration. -/
def GoodShell (ν : CriticalState) (m : Magnetization) (r k : ℕ) (ε : ℝ) : Prop :=
  ∀ (T : Finset Site) (o : Site), translate o (box (k * r)) ⊆ T →
    ∃ s : ℕ, r < s ∧ s ≤ k * r ∧
      ∀ i : Site, latticeRadius (i - o) = s → m T o r i ≤ ε * Real.sqrt (density ν s)

/-- The endpoint y is compared in the same ordinary domain T. -/
def SingleLeg (ν : CriticalState) (m : Magnetization) (r b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o : Site), translate o (box (b * r)) ⊆ T →
    ∀ y ∈ T, b * r ≤ latticeRadius (y - o) →
      m T o r y ≤ C / Real.sqrt (density ν r) * G T o y

/-- No assumptions are made on the domain between the two buffers. -/
def DoubleLeg (ν : CriticalState) (g : Pairing) (r b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o p : Site), translate o (box (b * r)) ⊆ T →
    translate p (box (b * r)) ⊆ T → 2 * (b * r) ≤ latticeRadius (p - o) →
      g T o p r ≤ C / density ν r * G T o p

/-- The separator bound after applying the one-field covariance estimate. -/
def SingleStep (m : Magnetization) (r : ℕ) : Prop :=
  ∀ (T : Finset Site) (o : Site) (s : ℕ), r < s → translate o (box s) ⊆ T →
    ∀ y ∈ T, s < latticeRadius (y - o) → ∀ q A B : ℝ, 0 < q → 0 ≤ A → 0 ≤ B →
      (∀ i j : Site, latticeRadius (i - o) = s → latticeRadius (j - o) = s → q ≤ G T i j) →
      (∀ i : Site, latticeRadius (i - o) = s → m T o r i ≤ A) →
      (∀ i : Site, latticeRadius (i - o) = s →
        G T y i + m T o r y * m T o r i ≤ B) →
      q * m T o r y ≤ 2 * A * B

/-- The separator bound after conditioning on both wire signs. -/
def DoubleStep (m : Magnetization) (g : Pairing) (r : ℕ) : Prop :=
  ∀ (T : Finset Site) (o p : Site) (s : ℕ), r < s → translate o (box s) ⊆ T →
    translate p (box r) ⊆ T → s + r < latticeRadius (p - o) →
    ∀ q A B : ℝ, 0 < q → 0 ≤ A → 0 ≤ B →
      (∀ i j : Site, latticeRadius (i - o) = s → latticeRadius (j - o) = s → q ≤ G T i j) →
      (∀ i : Site, latticeRadius (i - o) = s →
        m T o r i + g T o p r * m T p r i ≤ A) →
      (∀ i : Site, latticeRadius (i - o) = s →
        m T p r i + g T o p r * m T o r i ≤ B) →
      q * g T o p r ≤ 2 * A * B

end IsingI.WireBound
end
