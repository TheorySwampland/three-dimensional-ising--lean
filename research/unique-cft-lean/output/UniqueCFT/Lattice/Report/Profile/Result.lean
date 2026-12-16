module

public import UniqueCFT.Lattice.Report.Profile.Actual
public import UniqueCFT.Analysis.Rigidity.Profile.RadialUpgrade
public import UniqueCFT.Lattice.Report.Profile.Power

/-! The bilinear table of physical markings has a smooth kernel
on the punctured displacement space, with arbitrary order reverse
approximation at integer points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Radial Resampling Rigidity.Profile
open scoped TensorProduct

set_option synthInstance.maxSize 4096

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}
    {n : ℕ} {T : Reading b n Y}
    {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {D : Mark B H →ₗ[ℝ] Z} {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}

theorem table_scheme (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hn : 2 ≤ n) (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (hF : ∀ X, D (L (Posterior.reverse w a q T X)) = F (D (L X)))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (A v) ∈ extended b w a q)
    (hU : ∀ u, Posterior.reverse w a q T (U u) - U (E u) ∈ extended b w a q) :
    Scheme (V := V →L[ℝ] W →L[ℝ] Z) n (Rigidity.Profile.radial (Fin 3))
      (coupling A E F) (table L D J U) :=
  radial_scheme (V := V →L[ℝ] W →L[ℝ] Z) hn
    (table_change h hq ho hL hz hF hJ hU) (table_high hL hz hq hs D J U)

end UniqueCFT.Report.Profile
end
