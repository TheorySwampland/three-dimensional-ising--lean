module

public import StressTensor.IsingIII.Covariance.Scaled
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing the diagonal cutoff in the vacuum two-point formula.
Both the sum and the integral converge absolutely. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor} {f : Point 2 → ℝ}

/-- The moving pair law identifies the value away from the single
exceptional integration point. The lattice factor is exactly a⁻⁶. -/
theorem tendsto_scaledSample (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (hc : Continuous f) {x : Point 2} (hx : x ≠ 0) :
    Tendsto (fun a => scaledSample (latticeCovariance ν ℓ A D) f a x) (𝓝[>] 0)
      (𝓝 (C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) * f x)) := by
  have hv : Tendsto (fun a => latticePoint a (roundSite a x)) (𝓝[>] 0) (𝓝 x) :=
    sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ ha => nearest _ ha) 0
  obtain ⟨he, hp⟩ := ht x hx A D hA htA hD htD
  rw [← he]
  refine ((hp (fun a => roundSite a x) hv).mul ((hc.tendsto x).comp hv)).congr fun a => ?_
  rw [pair_at_origin]
  rfl

/-- Pass from the nearest-site samples to the integral on the whole
space. Neither a finite cutoff nor a prescribed approach to zero is used. -/
theorem scaled_limit {g : Site → ℝ} {F : Point 2 → ℝ}
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ y : Site, |g y| ≤ B / (1 + radius (latticePoint 1 y)) ^ 6)
    (hf : ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2))
    (hl : ∀ x : Point 2, x ≠ 0 →
      Tendsto (fun a => scaledSample g f a x) (𝓝[>] 0) (𝓝 (F x))) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site => |g y * f (latticePoint a y)|)) ∧
    Integrable F volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ * ∑' y, g y * f (latticePoint a y))
      (𝓝[>] 0) (𝓝 (∫ x, F x)) := by
  obtain ⟨M, hM, hf⟩ := hf
  have hs (a : ℝ) (ha : 0 < a) := summable_sample hg hM hf ha
  obtain ⟨B, hB, hg⟩ := hg
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hi := hpos.mono fun a ha => (integral_scaledSample ha (hs a ha)).1.aestronglyMeasurable
  have hx : ∀ᵐ x : Point 2 ∂volume, x ≠ 0 := volume.ae_ne _
  have ht := hx.mono hl
  have hd := integrable_majorant.const_mul (B * M)
  obtain ⟨s, hlim, hmeas⟩ := exists_seq_forall_of_frequently hi.frequently
  have hm : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (ht.mono fun _ h => h.comp hlim)
  refine ⟨hs, hd.mono' hm ?_, ?_⟩
  · exact hx.mono fun x h => le_of_tendsto (hl x h).norm
      (hpos.mono fun _ ha => scaledSample_bound hB hg hM hf ha h)
  have hb := hpos.mono fun _ ha => hx.mono fun _ h => scaledSample_bound hB hg hM hf ha h
  exact (tendsto_integral_filter_of_dominated_convergence _ hi hb hd ht).congr'
    (hpos.mono fun a ha => (integral_scaledSample ha (hs a ha)).2)

/-- Vacuum two-point convergence for a continuous test with fourth-order
vanishing at the origin and at most quadratic growth at infinity. -/
theorem subtracted_of_bound (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (hc : Continuous f)
    (hf : ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2)) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site =>
      |latticeCovariance ν ℓ A D y * f (latticePoint a y)|)) ∧
    Integrable (fun x => C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) * f x)
      volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ * ∑' y, latticeCovariance ν ℓ A D y * f (latticePoint a y))
      (𝓝[>] 0) (𝓝 (∫ x, C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) * f x)) :=
  scaled_limit (decay ht hA htA hD htD) hf
    (fun _ hx => tendsto_scaledSample ht hA htA hD htD hc hx)

end StressTensor.IsingIII.Covariance
