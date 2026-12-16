module

public import UniqueCFT.Model.Report.Null.DifferenceOrder
public import UniqueCFT.Lattice.Report.Null.Resampling.Invariant

/-! On the closed span of physical coordinates the deformed
invisible space is translation invariant. This also supplies
the finite order bound for every continuous marked readout. -/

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

theorem Readout.span_difference (m : Readout Q)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P j μ n hn Δ K)
    (hi : D.incl = (rapidNull (kernel w (encoded P μ K w a)) a).subtype)
    (hl : let _ := localTopology P.menu.A; ScalarRead m.L)
    {q : A ⊗[ℝ] Space P.menu.A}
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (i : Site) :
    (∀ x ∈ LinearMap.range Q.σ, shiftA A P.menu.A i x ∈ LinearMap.range Q.σ) ∧
    ∃ k : ℕ, ∀ f, m.L (((shiftA A P.menu.A i - 1)^k) f) = 0 := by
  have hs : ∀ x ∈ LinearMap.range Q.σ, shiftA A P.menu.A i x ∈ LinearMap.range Q.σ := by
    rw [he]
    exact Resampling.extended_shift_of_span B w a q hp i
  exact ⟨hs,m.fixed_difference hμ hcf h hi hl i hs⟩

end UniqueCFT.Report.Null
end
