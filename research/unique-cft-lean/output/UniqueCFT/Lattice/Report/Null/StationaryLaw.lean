module

public import UniqueCFT.Lattice.Report.Null.Resampling.Invariant
public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Arc.Far.Bounds

/-! The identities for the scalar functional of an algebra-valued
fixed point. A finite resampling changes the reading by an invisible
term, hence leaves the functional unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]

structure StationaryLaw (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (R : Module.End A (Arc.Local A Y)) (φ ψ : Y → Y) (ℓ : Arc.Local A Y →ₗ[A] A) : Prop where
  unit : ℓ (Arc.unit A Y) = 1
  invariant : ∀ x, ℓ (R x) = ℓ x
  shift : ∀ i x, ℓ (shiftA A Y i x) = ℓ x
  spin : ∀ x, ℓ ((tableSpin φ).baseChange A x) = ℓ x
  invert : ∀ x, ℓ ((tableInvert ψ).baseChange A x) = ℓ x
  kill : ∀ x ∈ Resampling.extended B w a q, ℓ x = 0
  continuous : let _ := localTopology Y
    ∀ (c : A) (l : A →ₗ[ℝ] ℝ), Continuous (fun f : ↥(localized Y) => l (ℓ (c ⊗ₜ[ℝ] f)))
  compatible : Resampling.Compatible w a q

variable {B : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {R : Module.End A (Arc.Local A Y)} {φ ψ : Y → Y} {ℓ : Arc.Local A Y →ₗ[A] A}

theorem StationaryLaw.resample (h : StationaryLaw B w a q R φ ψ ℓ) (k : ℕ) (x : Arc.Local A Y) :
    ℓ (Resampling.project B w a q k x) = ℓ x := by
  have he : Resampling.project B w a q k x - x ∈ Resampling.extended B w a q := by
    apply Arc.Far.finite_early (m := k)
    intro j hj
    rw [map_sub,Resampling.project_nested B w a q h.compatible k j hj,sub_self]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact h.kill _ he)

end UniqueCFT.Report.Null
end
