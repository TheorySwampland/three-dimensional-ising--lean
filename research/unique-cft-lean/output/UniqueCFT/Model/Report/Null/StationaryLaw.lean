module

public import UniqueCFT.Model.Report.Null.VacuumShift
public import UniqueCFT.Lattice.Report.Null.StationaryLaw

/-! The continuous stationary law comes from the normalized even
vacuum. Its compatibility with every finite conditional operator is
a consequence of annihilating the deformed invisible subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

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
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 0).scalar A)}
    (m : Marker Q)
    (hl : let _ := localTopology P.menu.A; ScalarRead (A := A) (E := ↥(localized P.menu.A))
      (H := ↥(level hcf.1 0)) m.L)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 0).scalar A).U y) = y)
    {q : A ⊗[ℝ] Space P.menu.A}
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include hi hl hm he hp in
theorem stationary_of_vacuum
    (hR : ∀ (i : Site) x, shiftA A P.menu.A i (Q.R x) - Q.R (shiftA A P.menu.A (n • i) x) ∈
      LinearMap.range Q.σ)
    (hS : QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A))
    (hI : QuotientSymmetry Q ((tableInvert ι).baseChange A))
    (hSI : Function.Commute ι P.menu.flip)
    (hunit : Q.R (Arc.unit A P.menu.A) = Arc.unit A P.menu.A) :
    ∃ ℓ : Arc.Local A P.menu.A →ₗ[A] A, StationaryLaw B w a q Q.R P.menu.flip ι ℓ := by
  have hc (y : level hcf.1 0) (hy : levelSpin hμ hcf 0 y = y) :
      ∃ c : ℝ, (realMode hμ hcf h hs hk hf hL hr hn 0).U y = c • Arc.one P.menu.A := by
    rw [realMode_section]
    exact section_zero_even hμ hcf hL h.realized y hy
  have hv : ∃ y, (realMode hμ hcf h hs hk hf hL hr hn 0).U y = Arc.one P.menu.A := by
    rw [realMode_section]
    exact section_unit hμ hcf hL h.realized
  obtain ⟨J,hJ,hC,hJ₁,hJ₂⟩ := m.stationary_projection hm a hS hI hSI
    (realMode_spin hμ hcf h hs hk hf hL hr hn 0) hc hv hunit
  refine ⟨J.comp m.L,hJ,fun x => ?_,?_,hJ₁,hJ₂,?_,?_,
    (Resampling.regularEnergy_of_span w a q hp).compatible⟩
  · rw [LinearMap.comp_apply,m.LR,hC]
    rfl
  · exact vacuum_shift hμ hcf h hs hk hf hL hr hn hi m hl he hp hR J hC hJ₁ hJ₂
  · intro x hx
    rw [LinearMap.comp_apply,m.toReadout.kill_range (he.symm ▸ hx),map_zero]
  intro _ c l
  exact hl c (l.comp (J.restrictScalars ℝ))

end UniqueCFT.Report.Null
end
