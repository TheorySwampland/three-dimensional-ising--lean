module

public import UniqueCFT.Lattice.Report.Null.StationaryLaw
public import UniqueCFT.Lattice.Report.Arc.CubeSymmetry
public import UniqueCFT.Lattice.Report.Arc.EdgeLimit
public import UniqueCFT.Lattice.Report.Arc.Susceptibility

/-! The stationary scalar law has the two symmetries used by the
translated boundary terms of the actual block transition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.StationaryLaw

open QFTModel.Ising3D Radial Spatial Arc
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    {B : Base A} {w : Weight}

theorem meanContinuous {a : Y} {q : A ⊗[ℝ] Space Y}
    {R : Module.End A (Local A Y)} {φ ψ : Y → Y} {ℓ : Local A Y →ₗ[A] A}
    (h : StationaryLaw B w a q R φ ψ ℓ) : MeanContinuous ℓ := h.continuous

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {a : P.menu.A} {D : Step P n w a} {q : A ⊗[ℝ] Space P.menu.A}
    {ℓ : Local A P.menu.A →ₗ[A] A}

theorem symmetricRows (M : MenuAction Cube.action P.menu)
    (h : StationaryLaw B w a q (Posterior.reverse w a q (report B D q))
      P.menu.flip (M.act Cube.negative) ℓ)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ho : Odd n) (hv : Posterior.Solved w a q (report B D q))
    (hneg : (Cube.action.relabel M.act Cube.negative).SymmetricRing w q) :
    SymmetricRows (Posterior.reverse w a q (report B D q)) ℓ P.menu.flip (M.act Cube.negative) := by
  have hc := Resampling.regularEnergy_of_span w a q hp
  refine ⟨P.menu.involutive,Cube.negative_involutive M.act,M.flip _,h.unit,h.shift,h.invert,
    h.invariant,?_,?_⟩
  · rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
    exact hv.relabel hc (spin_of_span q hp) (report_spin B D q ho)
  rw [← Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
  exact hv.relabel hc hneg (report_spatial B D q ho M Cube.negative)

end UniqueCFT.Report.Null.StationaryLaw
end
