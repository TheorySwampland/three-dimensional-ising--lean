module

public import UniqueCFT.Model.Report.Null.Coarse
public import UniqueCFT.Lattice.Report.Arc.LayerUnique
public import UniqueCFT.Lattice.Report.Arc.PhysicalContract

/-! Uniform uniqueness for the physical reverse posterior over
every finite coefficient algebra, including the lower order ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

open Filter

variable {ν : CriticalState} {p : NormalizationTest} {L : ℝ}

theorem physical_uniqueness (P : Protocol ν p) (w : Weight) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      {b : Base A} {a : P.menu.A} (D : Step P n w a) {q : A ⊗[ℝ] Space P.menu.A}
      {T : Reading b n P.menu.A}, Resampling.realPart b q ∈ D.inputs →
      |D.gain (Resampling.realPart b q)| < L*n → T.Matches D q → Odd n →
      Posterior.Solved w a q T → UniqueStationary (Posterior.reverse w a q T) := by
  filter_upwards [eventual_contract P w hL] with n hn A _ _ _ b a D q T hu hb ht ho h
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  exact h.unique hu ht ho (hn D hu hb (coarse hu) (coarse_apply hu)) (coarse_apply hu)

end UniqueCFT.Report.Arc
end
