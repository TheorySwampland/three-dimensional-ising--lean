module

public import UniqueCFT.Model.Report.Null.PhysicalShift
public import UniqueCFT.Lattice.Report.Null.Resampling.Invariant

/-! Finite translation order and translation invariance at degree
three for regular deformations of the actual report energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {Δ : ℝ} {K : Kernel P.menu.A}
    {w : Weight} {a : P.menu.A} {n : ℕ} {hn : 0 < n} {j : P.menu.I}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] {B : Base A}
    {D : Mode ℝ ↥(localized P.menu.A) ↥(rapidNull (kernel w (encoded P μ K w a)) a) H}
    {Q : System B (D.scalar A)}

theorem Readout.energy_difference (m : Readout Q)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P j μ n hn Δ K)
    (hi : D.incl = (rapidNull (kernel w (encoded P μ K w a)) a).subtype)
    (hl : let _ := localTopology P.menu.A; ScalarRead m.L)
    {q : A ⊗[ℝ] Space P.menu.A}
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hp : Resampling.RegularEnergy w a q)
    (i : Site) :
    (∀ x ∈ LinearMap.range Q.σ, shiftA A P.menu.A i x ∈ LinearMap.range Q.σ) ∧
    ∃ k : ℕ, ∀ f, m.L (((shiftA A P.menu.A i - 1)^k) f) = 0 := by
  have hs : ∀ x ∈ LinearMap.range Q.σ, shiftA A P.menu.A i x ∈ LinearMap.range Q.σ := by
    rw [he]
    exact Resampling.extended_shift B w a q hp i
  exact ⟨hs,m.fixed_difference hμ hcf h hi hl i hs⟩

end UniqueCFT.Report.Null

namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central finite_level)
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
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}
    (m : Marker Q)
    (hl : let _ := localTopology P.menu.A; ScalarRead (A := A) (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 3)) m.L)
    {q : A ⊗[ℝ] Space P.menu.A}
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hp : Resampling.RegularEnergy w a q)
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (hR : ∀ (i : Site) x, shiftA A P.menu.A i (Q.R x) - Q.R (shiftA A P.menu.A (n • i) x) ∈
      LinearMap.range Q.σ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include hl he hp hi hR

theorem physical_projected_shift_energy {V : Type} [AddCommGroup V] [Module A V]
    (π : (A ⊗[ℝ] ↥(level hcf.1 3)) →ₗ[A] V) (j : V →ₗ[A] (A ⊗[ℝ] ↥(level hcf.1 3)))
    (hj : ∀ y, π (j y) = y)
    (hc : ∀ y, π (m.C y) = π (m.C (j (π y))))
    (hS : ∀ x, π (m.L ((tableSpin P.menu.flip).baseChange A x)) = π (m.L x))
    (hI : ∀ x, π (m.L ((tableInvert ι).baseChange A x)) = π (m.L x))
    (i : Site) : ∀ x, π (m.L (shiftA A P.menu.A i x)) = π (m.L x) := by
  have := finite_level hμ hcf.1 3
  obtain ⟨ht,hf'⟩ := m.toReadout.energy_difference hμ hcf h rfl hl he hp i
  exact m.projected_shift (b := n) π j hj hc hS hI ht
    (fun x => by rw [shiftA_pow]; exact hR i x)
    (shiftA_spin A i P.menu.flip) (shiftA_invert A i ι)
    (physical_noLeading hμ hcf h hs hk hf hL hr hn Q hi) hf'

end UniqueCFT.Report.Null
end
