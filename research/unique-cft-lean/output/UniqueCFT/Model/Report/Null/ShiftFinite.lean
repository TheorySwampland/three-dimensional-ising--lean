module

public import UniqueCFT.Model.Report.Null.FiniteOrder
public import UniqueCFT.Model.Report.Null.FiniteLevels
public import UniqueCFT.Lattice.Report.Arc.Far.Bounds

/-! Low-mode truncation in finite-set form, and its application
to arbitrary high-order translation differences in the perturbed
resampling kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Truncation
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {R Δ : ℝ} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {i : P.menu.I} {w : Weight} {a : P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q)
    (L : ∀ e : ℝ, A ⊗[ℝ] ↥(localized P.menu.A) →ₗ[A] A ⊗[ℝ] ↥(level hcf.1 e))
    (hb : ∀ e, B.Small 1 (L e - (radialRead hμ hcf hL hr a e).baseChange A))
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 e)) (L e))
    (hz : ∀ e x, x ∈ Resampling.extended B w a q → L e x = 0)

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

include h hq hc hb hl hz

theorem finite_packet (d s : ℕ) :
    ∃ F : Finset ℝ, ∀ V, (∀ e ∈ F, L e V = 0) →
      Arc.Far.FiniteOrder d s (fun k => Resampling.project B w a q k V) := by
  obtain ⟨D,hD⟩ := finite_order hμ hcf h hL hr hq hc.compatible L hb hl hz d s
  obtain ⟨F,hF⟩ := finite_levels_test hμ hcf L D
  exact ⟨F,fun V hv => hD V (hF V hv)⟩

theorem shift_finite (d s : ℕ) (z : Site) :
    ∃ N : ℕ, ∀ V, Arc.Far.FiniteOrder d s (fun k => Resampling.project B w a q k
      (((shiftA A P.menu.A z - 1)^N) V)) := by
  obtain ⟨D,hD⟩ := finite_order hμ hcf h hL hr hq hc.compatible L hb hl hz d s
  obtain ⟨N,hN⟩ := finite_differences hμ hcf h hq hc L hl hz D z
  exact ⟨N,fun V => hD _ (hN V)⟩

end UniqueCFT.Report.Null
end
