module

public import StressTensor.Native.Cut.Pair
public import StressTensor.Bump.Main

/-! From bounded affine Fourier responses to the native traceless unit
window, on the chosen variance-normalized tangent. This precedes both
the point extraction and the detection of a nonzero stress direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open StressTensor.Native.Fourier
open QFTInfra.WightmanAxiom (WightmanFamily)
open Joint (probeScale)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}
    {β κ ω : ℝ} {d : ℕ → Stage} {l : ℕ → Values}

theorem exists_unit_pair (hlim : IsMagneticCFTLimit ν z μ W Δ)
    (hl : IsFullScalingLimit ν p η) (hμ : IsSubsequentialScalingLimit ν p a η)
    (hcf : IsConformalField η Δ) (hc : Experiment.Centered ν z β κ)
    (hu : ∀ A, ∃ κ' : ℝ, 0 < κ' ∧ BoundedCut ν (Bump.φ 1) A κ')
    (hω : 0 < ω) (hw : ω < 1) (hδ : Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0))
    (hM : ∀ j, (d j).δ^(-ω) < (d j).M)
    (h : ∀ j, (d j).Moments ν z (Bump.φ 1) (l j))
    (hr : Mirrors l) :
    ∃ Q : Shape hμ, Lower.Radial.UnitPair (Lower.Magnetic.of_tangent hμ hcf) Q
      (Experiment.reading ν z) (probeScale μ p) := by
  choose E hE using fun j => (h j).form hlim p hl hc.mass
  have hb (A : Tensor) : ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖(projected (E j)).eval A‖ ≤ C := by
    obtain ⟨_,hk,hk'⟩ := hu (project A)
    exact uniform (A := project A) (E := E) hlim hl hcf.1 hδ hω (fun j => (hM j).le) h hE
      (hc.mass (project A)) hk hk'
  have hd := defects hE (fun j => (h j).sine) hr
  obtain ⟨s,hs,Q,hQ⟩ := Kernel.extract_shape hμ (fun j => projected (E j))
    (fun j => projected_matches (hE j)) hb hd
  refine ⟨Q,?_⟩
  intro f g he A hA
  let hm := Lower.Magnetic.of_tangent hμ hcf
  have ht := pair_limit hlim hl hm hc Bump.phi_inner hω hw hδ hM h hE he hA
  exact tendsto_nhds_unique (ht.comp hs.tendsto_atTop)
    ((hQ A ⟨hm.vector f g,he.local hm⟩).const_mul _)

end StressTensor.Native.Cut
end
