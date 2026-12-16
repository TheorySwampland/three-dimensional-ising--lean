module

public import UniqueCFT.Model.Report.Null.ArcSpectrum
public import UniqueCFT.Model.Report.Null.FamilyOrder
public import UniqueCFT.Model.Report.Null.LowMode
public import UniqueCFT.Model.Report.Null.PosteriorLaw
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy
public import UniqueCFT.Lattice.Report.Arc.Far.Spatial

/-! The two strict low-level exclusions entering the boundary
calculation for an actual spin and inversion invariant report. -/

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
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

theorem LevelFamily.spectrum (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) :
    Arc.Far.Spectrum (E := fun e => A ⊗[ℝ] ↥(level hcf.1 e)) B w a q
      (fun e => (F.marker e).L) (fun e => (F.marker e).M) :=
  arc_spectrum hμ hcf h hs hk hf hL hr hn F.system F.marker hq hc.compatible
    F.reverse F.invisible F.continuous

variable (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

theorem LevelFamily.arc_gap
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hneg : (Cube.action.relabel G.act Cube.negative).SymmetricRing w q)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
        P.menu.flip (G.act Cube.negative) ℓ)
    (Z : Arc.Local A P.menu.A) (hz : ℓ Z = 0) (he : (tableSpin P.menu.flip).baseChange A Z = Z) :
    (∀ e ≤ 1, (F.marker e).L Z = 0) ∧
      ((tableInvert (G.act Cube.negative)).baseChange A Z = -Z →
        ∀ e ≤ 2, (F.marker e).L Z = 0) := by
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hv := Arc.Posterior.solved_report D hu hc.compatible ho
  have hS (e : ℝ) := hv.quotient_spin_energy ho (F.invisible e) (F.reverse e) hc hspin
  constructor
  · intro e hd
    exact low_even hμ hcf h hs hk hf hL hr hn (F.marker e) (F.normalized e) (hS e)
      he hd ℓ hℓ.unit (by rw [F.reverse]; exact hℓ.invariant)
      (fun x => hℓ.kill _ (by rw [← F.invisible e]; exact LinearMap.mem_range_self _ x)) hz
  intro hi e hd
  have hI := hv.quotient_negative_energy ho (F.invisible e) (F.reverse e) hc G hneg
  exact low_odd hμ hcf h hs hk hf hL hr hn (F.marker e) (F.normalized e) (hS e) he hd
    (G.central_invariant hs hk hf ho) hI hi

end UniqueCFT.Report.Null
end
