module

public import StressTensor.Kernel.Remote
public import StressTensor.KernelScale.Unit
public import StressTensor.KernelScale.Moving

/-! Apply the transfer theorem to the magnetic witness of the challenge.
The conversion of units is made once, before the mesh sequence and
before the choice of either record or cylinder. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Transfer
open UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {o : ℕ → Site} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {x : Point 2} {b t M Δ : ℝ}

theorem realization (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun a => (z a : ℝ) * normalization ν p a) (𝓝[>] 0) (𝓝 c⁻¹) ∧
      let η := μ.map (fun ω => c • ω)
      IsScaleCovariant η Δ ∧ IsFullScalingLimit ν p η ∧
      (∀ {a : ℕ → ℝ} (r : Realization ν p a η), Cubic r) ∧
      ∀ a : ℕ → ℝ, IsVanishingMesh a →
        ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Realization ν p (a ∘ s) η) := by
  obtain ⟨c, hc, hz, hs, hf, hr⟩ := KernelScale.realization_in_probe h p
  exact ⟨c, hc, hz, hs, hf, fun r => cubic r hs, hr⟩

/-- The density of the entire pair of finite endpoint records converges
in L² on the independent copies and on the joint sample. Its common
measurable representative is local on the two open limiting regions. -/
theorem cube_density (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x))
    (hb : 0 < b) (ht : b < t) :
    let A := inner a o b
    let B := outer a o t
    ∃ (C : ℝ) (k : Lp ℝ 2 (μ.toMeasure.prod μ.toMeasure))
      (v : Lp ℝ 2 (law μ)) (L : TemperedField × TemperedField → ℝ),
      1 ≤ C ∧ DensityLimit ((Copies.product r.measure).draw ν A B) C (pairMap μ k) ∧
      Tendsto (fun n => (sameSample r.measure A B n).lift
        (density (pair ν.val (A n) (B n)))) atTop (𝓝 v) ∧
      Measurable[(localField (ball x b)).prod (localField {w | t < dist w x})] L ∧
      k =ᵐ[μ.toMeasure.prod μ.toMeasure] L ∧
      v =ᵐ[law μ] (fun ω => L (ω.1, ω.1)) := by
  obtain ⟨g⟩ := gap r.limit.1 ho hb ht
  exact strong_density r g ((cubic r hs).inside ho hb) ((cubic r hs).outside ho (hb.trans ht))

/-- The same limit in the units of the original continuum witness.
Test vectors are first lifted by the fixed unit conversion. -/
theorem witness_projection {c : ℝ} (hc : 0 < c) (he : η = μ.map (fun ω => c • ω))
    (r : Realization ν p a η) (hs : IsScaleCovariant η Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x))
    (hb : 0 < b) (ht : b < t)
    {u : ℕ → Lp ℝ 2 (law η)} {y : Lp ℝ 2 μ.toMeasure}
    (hw : Weak ((bulkMap η).comp (KernelScale.change hc he).toLinearIsometry) u y)
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n)) :
    Tendsto (fun n => forecast r o t n (u n)) atTop
      (𝓝 (bulkMap η (KernelScale.change hc he
        ((space μ {w | t < dist w x}).starProjection y)))) := by
  have hw' : Weak (bulkMap η) u (KernelScale.change hc he y) := by
    intro v
    obtain ⟨w, rfl⟩ := (KernelScale.change hc he).surjective v
    rw [LinearIsometryEquiv.inner_map_map]
    exact hw w
  rw [KernelScale.change_projection hc he]
  exact shell_limit r hs ho hb ht hw' hu hl

end StressTensor.Kernel
end
