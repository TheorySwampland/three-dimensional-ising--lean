module

public import UniqueCFT.Lattice.Report.Profile.Many
public import UniqueCFT.Lattice.Report.Profile.Read
public import UniqueCFT.Lattice.Report.Arc.Far.ProfileHigh
public import UniqueCFT.Lattice.Report.Arc.Far.ProfileDrift
public import UniqueCFT.Analysis.Rigidity.Profile.MultiHigh
public import UniqueCFT.Analysis.Rigidity.Profile.GapUpgrade

/-! The full marked lattice table has one finite-dimensional input
slot at each insertion. The operators, spaces, and projection may
differ at all the marks. The estimates hold on every separated
configuration, including noncompact families near collisions. -/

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
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : ∀ i, V i ≃L[ℝ] V i} {F : Z ≃L[ℝ] Z}
    {D : Mark B H →ₗ[ℝ] Z} {J : ∀ i, V i →ₗ[ℝ] Local B Y}

theorem many_change (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0)
    (hF : ∀ X, D (L (Posterior.reverse w a q T X)) = F (D (L X)))
    (hJ : ∀ i v, Posterior.reverse w a q T (J i v) - J i (A i v) ∈ extended b w a q) :
    ∃ Q : ℕ, ∀ p, Control (separation ι) Q p
      (drift (V := ContinuousMultilinearMap ℝ V Z) n (manyCoupling A F) (fun z => many L D J z)) := by
  apply multi_change
  intro v l
  apply scalar_many
  refine (Far.profile_drift h hq ho hL hz (fun i => hJ i (v i)) (l.comp D)).congr ?_
  intro z
  rw [LinearMap.comp_apply,hF,map_sub l]
  rfl

omit [Fintype Y] in
theorem many_low (hL : let _ := localTopology Y; ScalarRead L)
    (D : Mark B H →ₗ[ℝ] Z) (J : ∀ i, V i →ₗ[ℝ] Local B Y) :
    PolynomialBound (V := ContinuousMultilinearMap ℝ V Z) (fun z => many L D J z) := by
  apply multi_low
  intro v l
  exact Far.profile_low hL (l.comp D) (fun i => J i (v i))

theorem many_high (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0) (hq : RegularEnergy w a q)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (D : Mark B H →ₗ[ℝ] Z) (J : ∀ i, V i →ₗ[ℝ] Local B Y) :
    SeparatedHigh (V := ContinuousMultilinearMap ℝ V Z) (separation ι) (fun z => many L D J z) := by
  apply multi_high (separation_stable ι) Separation.nonneg
  intro v l
  exact Far.profile_high hL hz hq hs (l.comp D) (fun i => J i (v i))

theorem many_scheme (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hn : 2 ≤ n) (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (hF : ∀ X, D (L (Posterior.reverse w a q T X)) = F (D (L X)))
    (hJ : ∀ i v, Posterior.reverse w a q T (J i v) - J i (A i v) ∈ extended b w a q) :
    Scheme (V := ContinuousMultilinearMap ℝ V Z) n (separation ι)
      (manyCoupling A F) (fun z => many L D J z) :=
  separation_scheme (V := ContinuousMultilinearMap ℝ V Z) hn
    (many_change h hq ho hL hz hF hJ) (many_low hL D J) (many_high hL hz hq hs D J)

end UniqueCFT.Report.Profile
end
