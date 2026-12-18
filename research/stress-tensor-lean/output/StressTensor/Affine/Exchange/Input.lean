module

public import StressTensor.Affine.Exchange.Precision
public import StressTensor.Affine.Exchange.Layer
public import StressTensor.Affine.Readout

/-! Two physical comparison experiments. The precision step is oriented
from weak to strong, independently of the order of the two grid scales.
Only the second experiment restricts displacements to the coarse mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Sharp (amplitude)
open UniqueCFT.Report.Response (size)
open StressTensor.Local (doubleIncrement)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

inductive Mode
  | grid
  | upgrade

def Mode.width (m : Mode) (s t : ℕ) : ℕ := match m with
  | .grid => s
  | .upgrade => t

def Mode.step (m : Mode) (t : ℕ) : ℕ := match m with
  | .grid => 1
  | .upgrade => t

def low (ν : CriticalState) (s t : ℕ) := min (amplitude ν s) (amplitude ν t)

def high (ν : CriticalState) (s t : ℕ) := max (amplitude ν s) (amplitude ν t)

variable (ν : CriticalState) (m : Mode) (D : Finset Site) (s t : ℕ)

def table {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (p : ↥D → ι) (q : ↥D → κ) : Finset ι → Finset κ → Operator :=
  match m with
  | .grid => grid ν D (strength ν s) p q
  | .upgrade => precision ν D p (level q (low ν s t) (high ν s t))

/-- Both grids are anchored at the centers of the selected sites. -/
def mixed (x y : Site) : Operator :=
  doubleIncrement (table ν m D s t (label D (m.width s t) x) (label D t y))
    (origin D (m.width s t) x) (origin D t y)

/-- Relative coordinates of the selected row, centered on the column. -/
def entry (A : Tensor) (x : Site) : Reading :=
  mixed ν m D s t x 0 (velocity A 0)

variable {ν m D s t} {A : Tensor}

theorem entry_grid (ν : CriticalState) (r s t : ℕ) (A : Tensor) (x : Site) :
    entry ν .grid (box r) s t A x = gridEntry ν r s t (amplitude ν s) A x := rfl

theorem entry_upgrade (ν : CriticalState) (r s t : ℕ) (A : Tensor) (x : Site) :
    entry ν .upgrade (box r) s t A x =
      precisionEntry ν r t (low ν s t) (high ν s t) A x := rfl

theorem mixed_local (ν : CriticalState) (m : Mode) (D : Finset Site) (s t : ℕ)
    (x y : Site) (u : Speed) :
    UniqueCFT.Mixing.SpinLocal D (mixed ν m D s t x y u) := by
  cases m
  · exact double_local _ (grid_local _ _ _ _ _) _ _ _
  · exact double_local _ (precision_local _ _ _ _) _ _ _

/-- The microscopic input for same-center telescoping and comparison to
the off-center calculation box. The exponent 12 is fixed, allowing
degree 7 in the row displacement and degree 5 in the support radius. -/
structure Decay (ν : CriticalState) (A : Tensor) (s t : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  spatial : ∀ (m : Mode) (n : ℕ), 1 ≤ n → ∀ i : Site,
    let x := m.step t • i
    (1 + ‖offset t x 0‖)^12 * size ν (entry ν m (box (n*t)) s t A x) ≤ B
  shrink : ∀ (m : Mode) (n : ℕ), 4 ≤ n → ∀ i : Site,
    let x := m.step t • i
    4*latticeRadius x ≤ n*t → ∀ (y : Site) (l : ℕ), 4*latticeRadius y ≤ 3*l →
    box (n*t) ⊆ translate y (box l) →
    (n : ℝ)^12 * size ν (entry ν m (translate y (box l)) s t A x -
      entry ν m (box (n*t)) s t A x) ≤ B

/-- Only genuinely distant cells with at least one visible window
coefficient require this estimate, which allows a boundary cell. -/
def Distant (ν : CriticalState) (A : Tensor) (R : ℝ) (s t : ℕ) (c B : ℝ) : Prop :=
  ∀ (m : Mode) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
    (x ∈ innerBox R ∨ y ∈ innerBox R) → (∃ i : Site, m.step t • i = x-y) →
    c*R ≤ (latticeRadius (x-y) : ℝ) → ∀ z ∈ ({x,y} : Finset Site),
    size ν (mixed ν m (outerBox R) s t x y (velocity A z)) ≤ B * ((t : ℝ)/R)^10

end StressTensor.Affine.Exchange
end
