module

public import UniqueCFT.Model.Report.Null.PairMotion
public import UniqueCFT.Model.Report.Null.FamilyOrder
public import UniqueCFT.Model.Report.Null.PosteriorLaw

/-! The projected third level is a reducing summand of the actual
marker. Both compression identities use the same solved posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

theorem LevelFamily.arc_inclusion
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q) :
    (∀ y, levelProject hμ hcf A 3 ((F.marker 3).C y) =
      levelProject hμ hcf A 3 ((F.marker 3).C
        (levelInclude hμ hcf A 3 (levelProject hμ hcf A 3 y)))) ∧
    ∀ y, levelInclude hμ hcf A 3
      (levelProject hμ hcf A 3 ((F.marker 3).C (levelInclude hμ hcf A 3 y))) =
        (F.marker 3).C (levelInclude hμ hcf A 3 y) := by
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hv := Arc.Posterior.solved_report D hu hc.compatible ho
  exact ⟨(mark_generators_energy hμ hcf h hs hk hf hL hr hn (F.marker 3) (F.normalized 3)
    G ho (F.invisible 3) (F.reverse 3) hc hspin hact hv).1,
    PairMarker.included_C hμ hcf h hs hk hf hL hr hn (F.marker 3) (F.normalized 3)
      G ho (F.invisible 3) (F.reverse 3) hc hspin hact hv⟩

end UniqueCFT.Report.Null
end
