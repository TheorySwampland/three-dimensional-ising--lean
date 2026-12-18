module

public import StressTensor.Shear.Exterior
public import StressTensor.Separation.Basic
public import UniqueCFT.Conformal.Radial.ProductContinuous
public import UniqueCFT.Conformal.Radial.Insertion

/-! Matrix elements between spherical eigenstates at the origin and at
infinity. The magnetic insertions are normalized using their own degree.
A set of intermediate centers determines an unordered integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)

def point (u : Space μ) (z : Point 2) (r : ℝ) : Ambient μ :=
  (r^Δ)⁻¹ • place hμ hs z r u.val

def outer (y : Space μ) (R : ℝ) : Ambient μ :=
  (R^3) • move hs (-Real.log R) y.val

/-- Radius choices for the origin, magnetic centers and infinity. -/
structure Cut where
  width : Point 2 → ℝ
  limit : ℝ

/-- Open balls may touch one another, but do not overlap. -/
structure Fits (S : Finset (Point 2)) (b : Cut) : Prop where
  positive : ∀ z ∈ S, 0 < b.width z
  limit : 0 < b.limit
  outer : ∀ z ∈ S, radius z + b.width z ≤ b.limit
  apart : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → b.width z + b.width w ≤ radius (z-w)

def insertion (x u : Space μ) (z : Point 2) (r : ℝ) : Ambient μ :=
  if z = 0 then profile hs x r else point hμ hs u z r

def slot (x y u : Space μ) (S : Finset (Point 2)) (b : Cut) :
    Option S → Ambient μ
  | none => outer hs y b.limit
  | some z => insertion hμ hs x u z.val (b.width z.val)

def moment (x y u : Space μ) (S : Finset (Point 2)) (b : Cut) : ℝ :=
  integralProduct (μ := μ) (slot hμ hs x y u S b)

def value (x y u : Space μ) (S : Finset (Point 2)) : ℝ :=
  if h : ∃ b, Fits S b then moment hμ hs x y u S h.choose else 0

def matrix (x y u : Space μ) : Separation.MatrixElement :=
  fun l => value hμ hs x y u (insert 0 l.toFinset)

theorem symmetric (x y u : Space μ) : Separation.Symmetric (matrix hμ hs x y u) := by
  intro l m h
  have he : l.toFinset = m.toFinset := by
    ext q
    simp only [List.mem_toFinset, h.mem_iff]
  rw [matrix,matrix,he]

end StressTensor.Shear.Element
end
