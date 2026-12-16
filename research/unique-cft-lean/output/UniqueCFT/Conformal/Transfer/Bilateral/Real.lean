module

public import UniqueCFT.Conformal.Transfer.Bilateral.Witness
public import UniqueCFT.Conformal.Transfer.Bilateral.Extension

/-! A single real local bulk representative for every matrix element
between projected remote readings. The reflected factor is on the
right, following the orientation of the lattice pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick (timeMirror)
open UniqueCFT.Transfer (farAbove proxyBall)
open scoped RealInnerProductSpace

theorem real_bilateral_bound (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (r : UniqueCFT.Transfer.Realization ν p a μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ x : Single.Plane μ →L[ℝ] Single.Plane μ, Single.FiniteClosure r (ball z h) x →
      ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖x‖ + 1) ∧
        ∀ F ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
        ∀ G ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
          (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |G ω| ≤ C) →
          ⟪Bilateral.plane μ F,x (Bilateral.plane μ G)⟫ =
            ∫ ω, F ω * w ω * G (timeMirror.sample ω) ∂μ.toMeasure := by
  obtain ⟨C,hC,H⟩ := Bilateral.probe_witness ν
  refine ⟨C,hC,?_⟩
  intro p a μ r z h hh x hx
  obtain ⟨w,hw,hb,he⟩ := H r z hh x hx
  exact ⟨w,hw,hb,Bilateral.extend (timeMirror.preserving r.limit) he⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem real_bilateral (r : UniqueCFT.Transfer.Realization ν p a μ) (z : ℂ)
    {h : ℝ} (hh : 0 < h) (x : Single.Plane μ →L[ℝ] Single.Plane μ)
    (hx : Single.FiniteClosure r (ball z h) x) :
    ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure,
      ∀ F ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
        (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ C) →
      ∀ G ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
        (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |G ω| ≤ C) →
        ⟪Bilateral.plane μ F,x (Bilateral.plane μ G)⟫ =
          ∫ ω, F ω * w ω * G (timeMirror.sample ω) ∂μ.toMeasure := by
  obtain ⟨_,_,H⟩ := real_bilateral_bound ν
  obtain ⟨w,hw,_,he⟩ := H r z hh x hx
  exact ⟨w,hw,fun F hf _ => he F hf⟩

end UniqueCFT.StripWindow.Interior
end
