module

public import UniqueCFT.Model.Report.Null.Defect
public import UniqueCFT.Model.Report.Null.Covariance

/-! Correlation against a bounded distant test after finite table conditioning. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

theorem covariance_integral (h : Lift.Fixed P i μ n hn Δ K) (hL : Local K R)
    (a : P.menu.A) (hk : 10 ≤ k) (hr : r ≤ (k:ℝ)/4) (hs : box (2*k) ⊆ S)
    (u G : Ambient μ) (hu : u ∈ localSpace μ (inside r))
    (hG : G ∈ localSpace μ (outside (8*(k:ℝ))))
    (hA : 0 < A) (hB : 0 < B) (h₁ : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ A)
    (h₂ : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) :
    |⟪u,G⟫ - ⟪readField μ hL a S (fun x => Projection.mean μ K S x G),u⟫| ≤
      A*B*(3*Reach.budget (k/2) (box (2*k)) (box (2*k))) :=
  finite_defect hL a u G (fun x => covariance_bound h hk hr hs x u G hu hG hA hB h₁ h₂)

end UniqueCFT.Report.Null
end
