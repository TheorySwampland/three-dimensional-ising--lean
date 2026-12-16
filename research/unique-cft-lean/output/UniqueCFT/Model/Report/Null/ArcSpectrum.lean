module

public import UniqueCFT.Model.Report.Null.FarLevels
public import UniqueCFT.Model.Report.Null.FiniteOrder
public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum

/-! The physical scalar levels supply a finite spectral expansion for
each prescribed localization cost. Distinct powers of the fixed block
size separate the deformed marker spaces over the finite ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level finite_levels)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
    (Q : ∀ e, System B ((realMode hμ hcf h hs hk hf hL hr hn e).scalar A))
    (m : ∀ e, Marker (Q e))

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

theorem arc_spectrum (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.Compatible w a q)
    {T : Module.End A (Arc.Local A P.menu.A)}
    (hR : ∀ e, (Q e).R = T)
    (hσ : ∀ e, LinearMap.range (Q e).σ = Resampling.extended B w a q)
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (m e).L) :
    Arc.Far.Spectrum (E := fun e => A ⊗[ℝ] ↥(level hcf.1 e)) B w a q
      (fun e => (m e).L) (fun e => (m e).M) := by
  have hz (e : ℝ) (X : Arc.Local A P.menu.A) (he : X ∈ Resampling.extended B w a q) :
      (m e).L X = 0 := by
    rw [← hσ e] at he
    exact (m e).toReadout.kill_range he
  refine ⟨fun e => (m e).LM,Arc.Far.expand_orthogonal Q m hR hσ ?_,?_⟩
  · intro e f hef
    refine unit_gap ?_
    rw [realMode_value,realMode_value]
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact fun he => hef (mul_left_cancel₀ (neg_ne_zero.mpr hp.ne') (Real.exp_injective he))
  intro d p
  obtain ⟨N,hN⟩ := finite_order hμ hcf h hL hr hq hc (fun e => (m e).L)
    (fun e => (m e).Lbase) hl hz d p
  refine ⟨(finite_levels hμ hcf N).toFinset,fun V hV => hN V (fun e he => ?_)⟩
  by_cases hmem : e ∈ (finite_levels hμ hcf N).toFinset
  · exact hV e hmem
  exact absent_level hμ hcf he hmem _

end UniqueCFT.Report.Null
end
