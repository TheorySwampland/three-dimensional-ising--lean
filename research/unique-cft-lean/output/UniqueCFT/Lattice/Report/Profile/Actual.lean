module

public import UniqueCFT.Lattice.Report.Profile.Mark
public import UniqueCFT.Lattice.Report.Profile.Drift
public import UniqueCFT.Lattice.Report.Arc.Far.Pure
public import UniqueCFT.Analysis.Rigidity.Profile.SlotHigh

/-! Applying the two scalar estimates to actual finite-dimensional
markings on the posterior lattice. No uniformity in the choice of
vectors or output coordinate is required of the scalar bounds. -/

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

theorem table_change (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0)
    (hF : ∀ X, D (L (Posterior.reverse w a q T X)) = F (D (L X)))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (A v) ∈ extended b w a q)
    (hU : ∀ u, Posterior.reverse w a q T (U u) - U (E u) ∈ extended b w a q) :
    ∃ Q : ℕ, ∀ p, Control (Rigidity.Profile.radial (Fin 3)) Q p
      (drift (V := V →L[ℝ] W →L[ℝ] Z) n (coupling A E F) (table L D J U)) := by
  apply slot_change
  intro v u l
  apply scalar_pair
  refine (shift_bound h hq ho hL hz (l.comp D) (hJ v) (hU u)).congr fun z => ?_
  rw [LinearMap.comp_apply,map_sub L,map_sub D,hF,table_apply,table_apply]

theorem table_high (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0) (hq : RegularEnergy w a q)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (D : Mark B H →ₗ[ℝ] Z) (J : V →ₗ[ℝ] Local B Y) (U : W →ₗ[ℝ] Local B Y) :
    High (V := V →L[ℝ] W →L[ℝ] Z) (table L D J U) := by
  apply slot_high
  intro v u l
  rw [table_sample]
  exact Far.high hL hz hq hs _ _ _

end UniqueCFT.Report.Profile
end
