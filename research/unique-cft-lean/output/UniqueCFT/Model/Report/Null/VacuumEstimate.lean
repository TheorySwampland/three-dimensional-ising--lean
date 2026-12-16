module

public import UniqueCFT.Model.Report.Null.ArcSpectrum
public import UniqueCFT.Model.Report.Null.JetFamily
public import UniqueCFT.Model.Report.Null.ShiftFinite
public import UniqueCFT.Model.Report.Null.LowMode
public import UniqueCFT.Lattice.Report.Arc.RelabelRule
public import UniqueCFT.Lattice.Report.Arc.Far.Uniform
public import UniqueCFT.Lattice.Report.Arc.Far.MarkedVacuum
import Mathlib.Tactic.Linarith

/-! Vacuum two-leg decay and susceptibility for the actual deformed
posterior and its normalized marker family. No regularity or summability
hypothesis on the infinite set of insertion sites is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level finite_level)
open Arc.Far
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem LevelFamily.vacuum_estimate (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hT : Arc.Posterior.Solved w a q T)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (hS : ∀ d, QuotientSymmetry (F.system d) ((tableSpin P.menu.flip).baseChange A))
    (hv : Arc.ScalarDensity ℓ P.menu.flip ψ V)
    (hV : ∀ e < 3, (F.marker e).L V = 0) : Fourth ℓ V := by
  have hu := arc_spectrum hμ hcf h hs hk hf hL hr hn F.system F.marker hq hc.compatible
    F.reverse F.invisible F.continuous
  have hz (e : ℝ) (X : Arc.Local A P.menu.A) (he : X ∈ Resampling.extended B w a q) :
      (F.marker e).L X = 0 := by
    rw [← F.invisible e] at he
    exact (F.marker e).toReadout.kill_range he
  have ht := shift_finite hμ hcf h hL hr hq hc (fun e => (F.marker e).L)
    (fun e => (F.marker e).Lbase) F.continuous hz
  have hσ (e : ℝ) (X) : ℓ ((F.system e).σ X) = 0 :=
    hℓ.kill _ (by rw [← F.invisible e]; exact LinearMap.mem_range_self _ _)
  have hR (e : ℝ) (X) : ℓ ((F.system e).R X) = ℓ X := by rw [F.reverse,hℓ.invariant]
  have hm (e : ℝ) (x) :
      Arc.Posterior.reverse w a q T ((F.marker e).M x) -
        (F.marker e).M ((F.marker e).C x) ∈ Resampling.extended B w a q := by
    rw [← F.reverse e,← F.invisible e]
    exact (F.marker e).RM x
  refine hu.vacuum hℓ P.menu.involutive hc hv ?_ hV ?_
  · intro Z he h₀ e hd
    exact low_even hμ hcf h hs hk hf hL hr hn (F.marker e) (F.normalized e) (hS e)
      he hd ℓ hℓ.unit (hR e) (hσ e) h₀
  intro l e he d hd x y
  let _ : FiniteDimensional ℝ (level hcf.1 e) := finite_level hμ hcf.1 e
  let _ : FiniteDimensional ℝ (level hcf.1 d) := finite_level hμ hcf.1 d
  exact marked_four hT hc ho hn hℓ ht l he hd (F.marker e).M (F.marker d).M
    (F.marker e).C (F.marker d).C (F.marker e).Cbase (F.marker d).Cbase (hm e) (hm d) x y

theorem LevelFamily.fourth
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ho : Odd n) (hT : Arc.Posterior.Solved w a q (Arc.report B D q))
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q)) P.menu.flip ψ ℓ)
    (hv : Arc.ScalarDensity ℓ P.menu.flip ψ V)
    (hV : ∀ e < 3, (F.marker e).L V = 0) : Fourth ℓ V :=
  F.vacuum_estimate hq (Resampling.regularEnergy_of_span w a q hp) ho hT hℓ
    (fun e => hT.quotient_spin ho (F.invisible e) (F.reverse e) hp) hv hV

theorem LevelFamily.susceptible
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ho : Odd n) (hT : Arc.Posterior.Solved w a q (Arc.report B D q))
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q)) P.menu.flip ψ ℓ)
    (hv : Arc.ScalarDensity ℓ P.menu.flip ψ V)
    (hV : ∀ e < 3, (F.marker e).L V = 0) : Arc.Susceptible ℓ V := by
  have hh := F.fourth hq hp ho hT hℓ hv hV
  refine susceptible_of_summable hℓ.meanContinuous (fun J l => ?_)
  obtain ⟨s,h₁,h₂⟩ := hh J l
  exact Beyond.summable ⟨s,by linarith,h₂⟩

end UniqueCFT.Report.Null
end
