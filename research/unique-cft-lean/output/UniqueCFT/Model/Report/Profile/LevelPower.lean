module

public import UniqueCFT.Model.Report.Null.FamilyOrder
public import UniqueCFT.Lattice.Report.Null.PowerRate
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! A choice of norm on the finite-dimensional tensor marking makes
the lifted physical coordinate matrix a continuous linear equivalence
with the prescribed two-sided growth estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}

open _root_.UniqueCFT.Radial (level finite_level)
open Rigidity.Arc (inducedGroup inducedSpace)

theorem critical_level_power (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T) (d : ℝ) :
    let _ := finite_level hμ hcf.1 d
    let _ := inducedGroup (A ⊗[ℝ] ↥(level hcf.1 d))
    let _ := inducedSpace (A ⊗[ℝ] ↥(level hcf.1 d))
    ∃ E : (A ⊗[ℝ] ↥(level hcf.1 d)) ≃L[ℝ] (A ⊗[ℝ] ↥(level hcf.1 d)),
      (∀ x, E x = (G.marker d).C x) ∧ PowerEstimate n B.order d E := by
  intro hfd hg hv
  have he : B.Small 1 ((G.marker d).C -
      algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn d).value • LinearMap.id) :=
    (G.marker d).Cbase
  rw [realMode_value] at he
  exact power_control (G.marker d).C (Real.exp_pos _) he

theorem critical_left (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T) (d : ℝ)
    (x : Arc.Local A P.menu.A) :
    (G.marker d).L (Arc.Posterior.reverse w a q T x) =
      (G.marker d).C ((G.marker d).L x) := by
  rw [← G.reverse d]
  exact (G.marker d).LR x

theorem critical_right (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T) (d : ℝ)
    (x : A ⊗[ℝ] ↥(level hcf.1 d)) :
    Arc.Posterior.reverse w a q T ((G.marker d).M x) -
      (G.marker d).M ((G.marker d).C x) ∈ Resampling.extended B w a q := by
  rw [← G.reverse d,← G.invisible d]
  exact (G.marker d).RM x

end UniqueCFT.Report.Profile
end
