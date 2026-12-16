module

public import UniqueCFT.Model.Report.Null.ArcSpatial
public import UniqueCFT.Lattice.Report.Arc.MarkerExchange

/-! The energy-three commutator on a compatible pair of physical
families. The high and low realisations use the same critical field
and the same posterior block. -/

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
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {b : Base A} {c : Base B}
    {q : A ⊗[ℝ] Space P.menu.A} {r : B ⊗[ℝ] Space P.menu.A}
    {T : Arc.Reading b n P.menu.A} {ℓ : Arc.Local B P.menu.A →ₗ[B] B}
    {V : Arc.Local B P.menu.A}

set_option maxHeartbeats 1100000
set_option diagnostics true
set_option diagnostics.threshold 3000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

theorem LevelFamily.commutes
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c r (Arc.report c D r))
    (δ : Arc.Differential A B) (M : MenuAction Cube.action P.menu)
    (hp : Arc.Posterior.Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hw : Arc.Posterior.WordLaw w a q q T)
    (hV : Arc.Ratio w a V (δ.dot.rTensor _ q))
    (hρ : δ.project.toLinearMap.rTensor _ q = r)
    (hτ : T.project c δ.project = Arc.report c D r)
    (hM : Arc.LowerEq (A := A) (B := B) (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      δ (F.marker 3).M (G.marker 3).M)
    (hC : Arc.LowerEq (A := A) (B := B) (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      δ (F.marker 3).C (G.marker 3).C)
    (hr₀ : Resampling.realPart c r = encoded P μ K w a)
    (hc₀ : Resampling.RegularEnergy w a r)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w r)
    (hneg : (Cube.action.relabel M.act Cube.negative).SymmetricRing w r)
    (hℓ : StationaryLaw c w a r (Arc.Posterior.reverse w a r (Arc.report c D r))
      P.menu.flip (M.act Cube.negative) ℓ)
    (hv : Arc.ScalarDensity ℓ P.menu.flip (M.act Cube.negative) V) :
    let R := Arc.Posterior.reverse w a r (Arc.report c D r)
    let I := δ.insertion c T R 0 (Arc.unit B P.menu.A)
    Arc.SymmetricRows R ℓ P.menu.flip (M.act Cube.negative) →
    Arc.ScalarDensity ℓ P.menu.flip (M.act Cube.negative) I →
    Arc.RapidZero a (Arc.transported n R V I - V) →
    Arc.Posterior.Commutes (Y := P.menu.A) (H := ↥(level hcf.1 3)) δ (G.marker 3).L (F.marker 3).M
      (F.marker 3).C V hn := by
  intro _ _ hS hi hW
  have ht := Arc.marker_commutes (Y := P.menu.A) (H := ↥(level hcf.1 3))
    (P := F.system 3) (Q := G.system 3) (q := q) (r := r) (T := T) (S := Arc.report c D r)
    (w := w) (a := a) (V := V) (ℓ := ℓ) (φ := P.menu.flip) (ψ := M.act Cube.negative)
    (F.marker 3) (G.marker 3) δ hn hp hc ho hw hV (G.continuous 3) hρ hτ hM hC
    (F.reverse 3) (G.reverse 3) (F.invisible 3) (G.invisible 3)
    hS hv hi hW (G.spatial hr₀ hc₀ ho M hspin hneg hℓ)
  exact ht

end UniqueCFT.Report.Null
end
