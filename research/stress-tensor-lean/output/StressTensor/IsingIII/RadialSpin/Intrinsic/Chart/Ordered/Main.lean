module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Ordered.Word
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Ordered.Tail
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit

/-! Strong physical limit of plane projections of reflected magnetic
words. The independent masses are taken to the limit in each slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ} {n : ℕ}
    (h : IsMagneticCFTLimit ν z η R Δ) (M : RealTime.Unit.Model η R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law η p))
    {X : Config 2 n}

theorem tendsto_ordered_plane (hX : OPE.Buffered.Magnetic.Ordered X)
    (g : Fin n → ℕ → RealTest)
    (hg : ∀ i, Joint.Pinches (X i) (fun k => Wick.timeMirror.pull (g i k)))
    (c : Fin n → ℕ → ℝ) {b : Fin n → ℝ} (hc : ∀ i, Tendsto (c i) atTop (𝓝 (b i)))
    {F : ℕ → Ambient (Probe.law η p)}
    (hF : ∀ᶠ k in atTop, F k =ᵐ[(Probe.law η p).toMeasure]
      fun ω => ∏ i, (Joint.probeScale η p * (c i k * ω (g i k)))) :
    Tendsto (fun k => (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (complexVector (F k))) atTop
      (𝓝 ((∏ i, b i) • M.identification hμ (OPE.Buffered.Magnetic.vector h X))) := by
  obtain ⟨N, u, hu, he⟩ := ordered_tail hX (fun i k => Wick.timeMirror.pull (g i k)) hg
  have hm : Tendsto (fun k => ∏ i, c i (k+N)) atTop (𝓝 (∏ i, b i)) :=
    tendsto_finsetProd (f := fun i k => c i (k+N)) _ fun i _ =>
      (hc i).comp (tendsto_add_atTop_nat N)
  have hw := ((M.identification hμ).continuous.tendsto _).comp
    (OPE.Buffered.Magnetic.tendsto_vector (u := u) h hX hu)
  rw [← tendsto_add_atTop_iff_nat N]
  refine (hm.smul hw).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat N).eventually hF] with k hk
  exact (ordered_plane_word h M hμ (u k) (fun i => g i (k+N)) (he k)
    (fun i => c i (k+N)) hk).symm

/-- A raw product can be used before dividing its windows by their masses.
A nonzero limiting mass makes the division exact on the common tail. -/
theorem tendsto_ordered_plane_normalized (hX : OPE.Buffered.Magnetic.Ordered X)
    (g : Fin n → ℕ → RealTest) (c : Fin n → ℕ → ℝ)
    (hg : ∀ i, Joint.Pinches (X i) (fun k => Wick.timeMirror.pull ((c i k)⁻¹ • g i k)))
    {b : Fin n → ℝ} (hc : ∀ i, Tendsto (c i) atTop (𝓝 (b i))) (hb : ∀ i, b i ≠ 0)
    {F : ℕ → Ambient (Probe.law η p)}
    (hF : ∀ᶠ k in atTop, F k =ᵐ[(Probe.law η p).toMeasure]
      fun ω => ∏ i, (Joint.probeScale η p * ω (g i k))) :
    Tendsto (fun k => (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (complexVector (F k))) atTop
      (𝓝 ((∏ i, b i) • M.identification hμ (OPE.Buffered.Magnetic.vector h X))) := by
  refine tendsto_ordered_plane h M hμ hX (fun i k => (c i k)⁻¹ • g i k) hg c hc ?_
  have hne : ∀ᶠ k in atTop, ∀ i, c i k ≠ 0 :=
    eventually_all.mpr fun i => (hc i).eventually_ne (hb i)
  filter_upwards [hF, hne] with k hk hn
  refine hk.trans (.of_forall fun ω => Finset.prod_congr rfl (fun i _ => ?_))
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hn i)]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
