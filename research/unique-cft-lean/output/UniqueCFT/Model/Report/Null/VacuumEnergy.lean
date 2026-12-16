module

public import UniqueCFT.Model.Report.Null.VacuumEstimate
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy
import Mathlib.Tactic.Linarith

/-! A regular symmetric coefficient chart yields the fourth-power
estimate directly. Existence of the posterior is supplied by the
physical fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ℓ : Local A Y →ₗ[A] A} {V : Local A Y}

theorem Fourth.susceptible (h : Fourth ℓ V) (hℓ : MeanContinuous ℓ) :
    Susceptible ℓ V := by
  refine susceptible_of_summable hℓ (fun J l => ?_)
  obtain ⟨s,h₁,h₂⟩ := h J l
  exact Beyond.summable ⟨s,by linarith,h₂⟩

end UniqueCFT.Report.Arc.Far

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

variable (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q)) P.menu.flip ψ ℓ)
    (hv : Arc.ScalarDensity ℓ P.menu.flip ψ V)
    (hV : ∀ e < 3, (F.marker e).L V = 0)

include F hq hc ho hspin hℓ hv hV

theorem LevelFamily.fourth_energy : Fourth ℓ V := by
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hT := Arc.Posterior.solved_report D hu hc.compatible ho
  exact F.vacuum_estimate hq hc ho hT hℓ
    (fun e => hT.quotient_spin_energy ho (F.invisible e) (F.reverse e) hc hspin) hv hV

theorem LevelFamily.susceptible_energy : Arc.Susceptible ℓ V :=
  (F.fourth_energy hq hc ho hspin hℓ hv hV).susceptible hℓ.meanContinuous

end UniqueCFT.Report.Null
end
