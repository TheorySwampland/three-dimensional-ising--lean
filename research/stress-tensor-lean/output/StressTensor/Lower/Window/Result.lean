module

public import StressTensor.Lower.Window.Integral

/-! A check on the units after the lattice template has been identified.
This route uses its one-slot limit. The independent derivation of the
initial nonzero direction uses radial windows instead. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Window

open MeasureTheory Filter QFTInfra.Foundation StressTensor.Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {Δ ρ : ℝ} {f : Fin 2 → RealTest}
    {L : ℝ → ℝ × ℝ} {B : Insertion μ} {H : Point 2 → Tensor} {T : StressInsertion}
    {R : WightmanFamily 2} {D : ShellData μ}

theorem represents_at (hμ : IsSubsequentialScalingLimit ν p a μ) (h : StressAt ν p μ L B)
    (hm : Magnetic μ Δ) (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (ht : Unit.SmearedScaleLimit ν z L T)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    (probeScale η p)⁻¹ ^ 2 * T.smeared 2 H f =
      ∫ x, ∫ φ, B x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure := by
  have hp : 0 < probeScale η p := (UniqueCFT.full_weak_limit_scale hl hn p).1
  rw [tendsto_nhds_unique (ht 2 f hf H hH) (exterior_limit hμ h hm hl hn hf hH hρ hc),
    inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 hp.ne')]
  simp only [response,pairing,Fin.prod_univ_two]

theorem represents_of_stress (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : StressAt ν p μ L B) (hm : Magnetic μ Δ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (ht : Unit.SmearedScaleLimit ν z L T) :
    Represents B T.smeared (probeScale η p) :=
  fun _ _ _ hf hH hρ hc => represents_at hμ h hm hl hn ht hf hH hρ
    (fun x hx i y hy => lt_trans (by linarith only [hρ]) (hc x hx i y hy))

theorem represents_of_strong (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (hw : IsMagneticCFTLimit ν z η R Δ)
    (h : Strong ν p μ z L D) (ht : Unit.SmearedScaleLimit ν z L T) :
    Represents D.stress T.smeared (probeScale η p) :=
  represents_of_stress (L := L) hμ (fun w x o ho ρ hρ => (h w x o ho ρ hρ).1)
    (Magnetic.of_tangent hμ hcf) hw.1.1 hw.2.1.nonzero ht

end StressTensor.Lower.Window
end
