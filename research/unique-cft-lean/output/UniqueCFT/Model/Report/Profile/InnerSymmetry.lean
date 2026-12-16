module

public import UniqueCFT.Model.Report.Null.PairAverage
public import UniqueCFT.Model.Report.Null.PairFrame
public import UniqueCFT.Model.Report.Null.CubeReading
public import UniqueCFT.Lattice.Report.Arc.InteriorFixed

/-! The interior reading of the strictly averaged section lies in
the scalar subspace. Both the differentiated vector and the density
insertion are invariant at the actual cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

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
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {q' : B ⊗[ℝ] Space P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' (Arc.report c D q'))
    (M : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q') (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q')
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q')

open Arc.Far

include hq hp ho hspin hg in
theorem inner_symmetric (δ : Arc.Differential A B) (V : Arc.Local B P.menu.A)
    (hVspin : (tableSpin P.menu.flip).baseChange B V = V)
    (hVcube : ∀ g, (Cube.action.reading M.act g).baseChange B V = V)
    (u : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (r : ℕ) :
    let X := Arc.Far.interior δ (F.pairAverage M) u V (Arc.taper hn r 0)
    Frame.output G 3 X =
      scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L X)) := by
  intro X
  have S := critical_solved hq hp (Arc.report_matches c D q') ho hs hk hf
  apply (Frame.coord B hμ hcf 3).injective
  rw [Frame.output_apply,LinearEquiv.apply_symm_apply,scalarFrame_coord]
  symm
  refine mark_reading_energy hμ hcf h hs hk hf hL hr hn (G.marker 3) (G.normalized 3)
    M ho (G.invisible 3) (G.reverse 3) hp hspin hg S X ?_ ?_
  · exact (interior_fixed δ (F.pairAverage M) u V (Arc.taper hn r 0)
      (Relabel.spin P.menu.flip P.menu.involutive) (fun _ => rfl)
      (F.pairAverage_spin M u) hVspin).symm
  exact fun g => (interior_fixed δ (F.pairAverage M) u V (Arc.taper hn r 0)
    (Cube.action.relabel M.act g) (taper_cube hn r g)
    (F.pairAverage_cube M g u) (hVcube g)).symm

end UniqueCFT.Report.Profile
end
