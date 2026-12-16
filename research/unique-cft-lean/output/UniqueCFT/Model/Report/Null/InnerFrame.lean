module

public import UniqueCFT.Model.Report.Null.InnerLegs
public import UniqueCFT.Model.Report.Null.PairAverageSub
public import UniqueCFT.Model.Report.Profile.InnerSymmetry
public import UniqueCFT.Lattice.Report.Arc.Contact.Coordinate

/-! The normalization error produced by orthogonal projection of
the energy-three output. The two families use the same field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct Topology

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
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {b : Base A} {c : Base B}
    {q : A ⊗[ℝ] Space P.menu.A} {r : B ⊗[ℝ] Space P.menu.A}
    {V : Arc.Local B P.menu.A}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

theorem LevelFamily.inner_frame
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c r (Arc.report c D r))
    (M : MenuAction Cube.action P.menu) (δ : Arc.Differential A B)
    (hp : Arc.Posterior.Solved w a q (Arc.report b D q))
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (hρ : δ.project.toLinearMap.rTensor _ q = r)
    (hr₀ : Resampling.realPart c r = encoded P μ K w a)
    (hc₀ : Resampling.RegularEnergy w a r)
    (hspin₀ : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w r)
    (hg₀ : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w r)
    (hV : Arc.Ratio w a V (δ.dot.rTensor _ q))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hcube : ∀ d, V = (Cube.action.reading M.act d).baseChange B V)
    (d i j : ℕ) (u : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Tendsto (fun k : ℕ =>
      let X := Arc.Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) u) V
        (Arc.taper hn (k/(d+1)+i) 0)
      ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j)) (Profile.Frame.output G 3 X) -
      ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
        (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L X)))) atTop (𝓝 0) := by
  have useCoord := Arc.Contact.interior_coord (U := ↥(scalarLevel hμ hcf))
    (H := ↥(level hcf.1 3)) (A := A) (B := B) (n := n)
    (Z := Profile.Frame B hμ hcf 3) (Y := P.menu.A) (w := w) (a := a)
    (V := V) (D := δ) (L := (G.marker 3).L) (M := F.pairSection) (M' := F.pairAverage M)
    (q := q) (r := r) (b := b)
    (O := Profile.Frame.output G 3) (G := (Profile.Frame.coord B hμ hcf 3).symm.toLinearMap)
    (P := levelProject hμ hcf B 3) (K := scalarFrame hμ hcf B)
    (C := (Profile.Frame.transfer G 3).toContinuousLinearMap) (T := F.pairScale)
    (d := d) (i := i) (j := j) (x := u) hn c
  refine useCoord ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hρ
  · exact hc₀
  · exact hV
  · as_aux_lemma => exact G.continuous 3
  · as_aux_lemma => exact G.annihilates 3
  · as_aux_lemma => exact F.pairAverage_sub M ho hc hspin hg hp
  · as_aux_lemma => exact Profile.Frame.output_apply G 3
  · as_aux_lemma =>
      exact Profile.inner_symmetric F G M hr₀ hc₀ ho hspin₀ hg₀ δ V hflip.symm
        (fun g => (hcube g).symm)

end UniqueCFT.Report.Null
end
