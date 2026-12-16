module

public import UniqueCFT.Model.Report.Null.DensityLower
public import UniqueCFT.Model.Report.Null.VacuumEnergy

/-! A symmetric tangent density represented both before and after
the posterior step has the required lattice decay. The radial gap
and the centered vacuum condition remove all low levels here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ d : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
variable {hμ hcf h hs hk hf hL hr hn}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (he : Resampling.realPart B q = encoded P μ K w a)
    {V I : Arc.Local A P.menu.A} {u : A ⊗[ℝ] Space P.menu.A}
    (hi : I ∈ Resampling.extended B w a q)
    (hV : Arc.Ratio w a V u)
    (hT : Arc.Ratio w a
      (Arc.transported n (Arc.Posterior.reverse w a q (Arc.report B D q)) V I) u)

    (hflip : V = (tableSpin P.menu.flip).baseChange A V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange A V)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
      P.menu.flip (M.act Cube.negative) ℓ)
    (hz : ℓ V = 0)

include F M ho hp hs' hq he hi hV hT hflip hG hℓ hz

theorem LevelFamily.density_fourth : Arc.Far.Fourth ℓ V := by
  have hu : Resampling.realPart B q ∈ D.inputs := he.symm ▸ stationary_input hs hk hf
  have S := Arc.Posterior.solved_report D hu hp.compatible ho
  have hv : Arc.ScalarDensity ℓ P.menu.flip (M.act Cube.negative) V := by
    refine ⟨hz,hflip.symm,?_⟩
    rw [← Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
    exact (hG Cube.negative).symm
  exact F.fourth_energy he hp ho hs' hℓ hv
    (F.density_lower M ho hp hs' hq S hi hV hT hflip hG hℓ hz)

theorem LevelFamily.density_susceptible : Arc.Susceptible ℓ V :=
  (F.density_fourth M ho hp hs' hq he hi hV hT hflip hG hℓ hz).susceptible hℓ.meanContinuous

end UniqueCFT.Report.Null
end
