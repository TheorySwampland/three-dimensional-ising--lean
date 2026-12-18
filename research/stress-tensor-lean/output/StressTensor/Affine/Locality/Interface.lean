module

public import StressTensor.Affine.Grid
public import StressTensor.Affine.Locality.Moment

/-! Quantitative estimates before averaging the order of cells. A
finite setting consists of the model amplitudes and the visible sites.
Restrictions compare these only at sites of the smaller experiment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Setting (D : Finset Site) where
  b : Site → ℝ
  mask : Finset ↥D

variable {D E : Finset Site}

def Setting.read (q : Setting D) (ν : CriticalState) (u : Site → Point 2) :=
  meanScore ν D q.b u 0 q.mask

structure Valid (ν : CriticalState) (s : ℕ) (α d : ℝ) (q : Setting D) : Prop where
  upper : Dose ν s d q.b
  nonneg : ∀ i ∈ D, 0 ≤ q.b i
  lower : ∀ i ∈ D, α ≤ varianceScale ν s * q.b i ^ 2

def Change (q q' : Setting D) (x : Site) (s : ℕ) : Prop :=
  ∀ i : ↥D, 3 * s < latticeRadius (i.val - x) →
    q.b i.val = q'.b i.val ∧ (i ∈ q.mask ↔ i ∈ q'.mask)

def Restricts (q : Setting D) (e : Setting E) (h : E ⊆ D) : Prop :=
  ∀ i : ↥E, q.b i.val = e.b i.val ∧ (⟨i.val, h i.property⟩ ∈ q.mask ↔ i ∈ e.mask)

structure Window (D : Finset Site) (y : Site) (L : ℝ) : Prop where
  inside : ∀ i, (latticeRadius (i-y) : ℝ) ≤ L → i ∈ D
  outer : ∀ i ∈ D, (latticeRadius (i-y) : ℝ) ≤ 16 * L

def Spatial (ν : CriticalState) (A : Tensor) (s : ℕ) (α d N B : ℝ) : Prop :=
  ∀ (D : Finset Site) (x y : Site) (L : ℝ), (s:ℝ) ≤ L → Window D y L →
    (latticeRadius (x-y) : ℝ) ≤ 16 * L → ∀ z ∈ ({x,y} : Finset Site),
    ∀ a b c f : Setting D, Valid ν s α d a → Valid ν s α d b →
      Valid ν s α d c → Valid ν s α d f →
      Change a b x s → Change c f x s → Change a c y s → Change b f y s →
      let u := velocity A z
      L2Bound ν.val.toMeasure
        (fun σ => (f.read ν u σ - c.read ν u σ) - (b.read ν u σ - a.read ν u σ))
        (B * (1 + (latticeRadius (x-y) : ℝ) / s)^(-N))

def Shrink (ν : CriticalState) (A : Tensor) (s : ℕ) (α d N B : ℝ) : Prop :=
  ∀ (D E : Finset Site) (h : E ⊆ D) (y : Site) (L l : ℝ), (s:ℝ) ≤ l → l ≤ L →
    Window D y L → Window E y l →
    ∀ (a b : Setting D) (a' b' : Setting E), Valid ν s α d a → Valid ν s α d b →
      Change a b y s → Restricts a a' h → Restricts b b' h →
      let u := velocity A y
      L2Bound ν.val.toMeasure
        (fun σ => (b.read ν u σ - a.read ν u σ) - (b'.read ν u σ - a'.read ν u σ))
        (B * (l / s)^(-N))

def Estimates (ν : CriticalState) (A : Tensor) (α d : ℝ) : Prop :=
  ∀ N : ℝ, 0 ≤ N → ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop,
    Spatial ν A s α d N B ∧ Shrink ν A s α d N B

end StressTensor.Affine.Locality
end
