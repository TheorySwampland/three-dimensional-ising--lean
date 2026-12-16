module

public import UniqueCFT.Model.Report.Null.FarEstimate
public import UniqueCFT.Model.Report.Null.FamilyOrder

/-! Orthogonality uses the distinct physical multipliers and the
common invisible subspace, even though each level may have been
lifted by a different choice of auxiliary maps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (Q : ∀ d : ℝ, System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A))
    (m : ∀ d, Marker (Q d))
    (hR : ∀ d, (Q d).R = Arc.Posterior.reverse w a q T)
    (he : ∀ d, LinearMap.range (Q d).σ = Resampling.extended B w a q)

open Arc.Far

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

variable {ι τ : Type*} {C : ℝ} {U : ℕ} {J : ι → Arc.Local A P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

include hR he in
theorem far_marked
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q)
    (hl : let _ := localTopology P.menu.A; ∀ d, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 d)) (m d).L)
    (g : ι → Sample τ C U)
    (hJ : Framed ((Sample.scale τ C U).pull g) (fun i => (g i).u) (fun i => (g i).width) J)
    (hℓ : Arc.MeanContinuous ℓ) (h₀ : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (l : A →ₗ[ℝ] ℝ) (r : ℝ) :
    ∃ Q' : ℕ, ∀ N : ℕ, ∃ D' : ℕ, ∀ V : Arc.Local A P.menu.A, (∀ e < r, (m e).L V = 0) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i, (g i).R ^ N *
        |l (ℓ (Arc.prod A P.menu.A (J i) (shiftA A P.menu.A (g i).u V))) -
          ∑ e ∈ retainedLevels hμ hcf r D',
            l (ℓ (Arc.prod A P.menu.A (J i) (shiftA A P.menu.A (g i).u ((m e).M ((m e).L V)))))| ≤
              K * (g i).H ^ Q' := by
  refine far_levels hμ hcf h hL hr hq hp (fun d => (m d).L) (fun d => (m d).M)
    (fun d => (m d).Lbase) hl ?_ (fun d => (m d).LM)
    (physical_mark_orthogonal hμ hcf h hs hk hf hL hr hn Q m hR he)
    g hJ hℓ h₀ l r
  exact fun d X hx => (m d).toReadout.kill_range ((he d).symm ▸ hx)

end UniqueCFT.Report.Null
end

