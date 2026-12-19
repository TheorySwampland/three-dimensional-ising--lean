module

public import StressTensor.IsingIII.WardCharge.Observable.Window.Realized
public import StressTensor.IsingIII.WardCharge.Observable.Product.Main
public import StressTensor.Lower.Probe

/-! The shell integral represents the original stress window at every
magnetic degree. Each magnetic slot contributes one factor of the probe
scale, while the shell prediction itself uses the original stress units. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Filter QFTInfra.Foundation StressTensor.Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {ρ : ℝ}
    {L : ℝ → ℝ × ℝ} {B : Lower.Insertion μ} {H : Point 2 → Tensor}
    {T : StressInsertion}

/-- The lattice integral has the same limit along every vanishing mesh.
Only the one-slot stress limit and a nonzero weak field limit are needed. -/
theorem exterior_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : StressAt ν p μ L B) (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η)
    (hn : IsNonzeroLaw η) {m : ℕ} {f : Fin m → RealTest}
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ)
    (hc : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), ρ < ‖y - x‖) :
    Tendsto (fun b => smearedMoment ν z (L b⁻¹) b H f) (𝓝[>] 0)
      (𝓝 ((probeScale η p)^m * ∫ x, ∫ φ, B x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure)) := by
  apply UniqueCFT.tendsto_of_vanishing_mesh
  intro b hb
  apply tendsto_of_subseq_tendsto
  intro s hs
  have he : IsVanishingMesh (b ∘ s) := ⟨fun _ => hb.1 _, hb.2.comp hs⟩
  obtain ⟨t, _, ⟨w⟩⟩ := exists_realization (ν := ν)
    ((Lower.full_in_probe hμ hl hn).1.isSubsequentialScalingLimit he)
  obtain ⟨u, v, hu, hv, ht⟩ := physical_product w hl hn hf
  exact ⟨t, realized_window w h hu hv ht hf hH hρ hc⟩

/-- The shell represents the prescribed smeared stress, with no restriction
on mutual overlap among the exterior magnetic windows. -/
theorem represents_at (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : StressAt ν p μ L B) (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η)
    (hn : IsNonzeroLaw η) (ht : Unit.SmearedScaleLimit ν z L T)
    {m : ℕ} {f : Fin m → RealTest}
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ)
    (hc : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), ρ < ‖y - x‖) :
    (probeScale η p)⁻¹ ^ m * T.smeared m H f =
      ∫ x, ∫ φ, B x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure := by
  have hp : 0 < probeScale η p := (UniqueCFT.full_weak_limit_scale hl hn p).1
  rw [tendsto_nhds_unique (ht m f hf H hH) (exterior_limit hμ h hl hn hf hH hρ hc),
    inv_pow, inv_mul_cancel_left₀ (pow_ne_zero m hp.ne')]

end StressTensor.IsingIII.WardCharge.Observable
end
