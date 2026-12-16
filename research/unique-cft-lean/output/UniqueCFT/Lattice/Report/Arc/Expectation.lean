module

public import UniqueCFT.Lattice.Report.Arc.ActionEdge
public import UniqueCFT.Lattice.Report.Arc.ResponseUnique
public import UniqueCFT.Lattice.Report.Arc.ProjectLimit
public import UniqueCFT.Lattice.Report.Arc.EraseScore
public import UniqueCFT.Lattice.Report.Null.StationaryLaw

/-! Response of the full invariant expectation along a finite arc.
The derivative ring is allowed to differ from the source ring. The
first term accounts for the variation of the observable itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace Posterior

open Filter
open scoped Topology

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

variable {φ ψ : Y → Y} {L : Local A Y →ₗ[A] A} {ℓ : Local B Y →ₗ[B] B}

theorem expectation (hn : 2 ≤ n) (ho : Odd n)
    (h : Solved w a q T) (hr : Resampling.RegularEnergy w a q)
    (hL : StationaryLaw b w a q (reverse w a q T) φ ψ L)
    (hu : UniqueStationary (reverse w a q T))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hv : ScalarDensity ℓ φ ψ V) (ha : Susceptible ℓ V)
    (hℓ : StationaryLaw c w a (D.project.toLinearMap.rTensor _ q)
      (reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)) φ ψ ℓ)
    (hw : WordLaw w a (D.project.toLinearMap.rTensor _ q)
      (D.project.toLinearMap.rTensor _ q) (T.project c D.project))
    (hs : SymmetricRows (reverse w a (D.project.toLinearMap.rTensor _ q)
      (T.project c D.project)) ℓ φ ψ)
    (hi : ScalarDensity ℓ φ ψ (D.insertion c T (reverse w a
      (D.project.toLinearMap.rTensor _ q) (T.project c D.project)) 0 (unit B Y)))
    (hT : let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
      RapidZero a (transported n R V (D.insertion c T R 0 (unit B Y)) - V))
    (hg : ∀ J, SpatialBound n (meanToMark ℓ) J ℓ φ ψ)
    (F : Local A Y) (l : B →ₗ[ℝ] ℝ) :
    l (D.dot (L F)) = l (ℓ (D.dot.rTensor _ F)) +
      ∑' i, l (ℓ (prod B Y (D.project.toLinearMap.rTensor _ F) (shiftA B Y i V))) := by
  let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
  let U := D.insertion c T R
  have h₀ := h.project c D.project
  refine response_unique D hL.continuous hL.unit hL.invariant hℓ.continuous hℓ.unit
    hℓ.invariant hℓ.shift hu (h.lower_reverse c D) ha hv.mean ?_ F l
  intro G m J
  have hU (i) : ℓ (U i J) = 0 := Differential.read_insertion h₀ hw ℓ hℓ.resample i J
  refine response_of_density hn ho hs ha hv hi hT hU (hg _) hℓ.continuous ?_ m
  intro r p
  let χ := fun j => taper hn j 0
  let ζ := fun j => cellWeight (show 0<n by omega) (taper hn (j+1) 0)
  have ht : TendsOne χ := ⟨taper_limit hn 0,1,fun j => taper_bound hn j 0⟩
  have hz (s) (_ : s ∈ Seam.cell n 0) : TendsOne (fun j => ζ j s) :=
    ⟨fun z => (taper_limit hn 0 (n • z+s)).comp (tendsto_add_atTop_nat 1),
      1,fun j z => taper_bound hn (j+1) 0 _⟩
  have H := h.balance_limit c hr ho hV G χ ζ ht hz r p
  rw [h.lower_reverse c D] at H
  exact H

end Posterior

end UniqueCFT.Report.Arc
end
