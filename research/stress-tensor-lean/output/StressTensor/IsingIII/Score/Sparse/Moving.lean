module

public import StressTensor.IsingIII.Score.Sparse.Definition
import Mathlib.Tactic.Ring

/-! The physical range of the weighted stencil vanishes. Distinct limiting
stress positions therefore give exact agreement of the normalized moments
at all sufficiently fine meshes, uniformly in the magnetic positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {r : ℝ → ℕ} {W : Weight}

/-- The original calibration, mesh factors and normalization with the
weighted tensor in each stress slot. -/
def weightedMoment (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (W : Weight) (a : ℝ) {k m : ℕ} (p : Fin k → Site) (q : Fin m → Site)
    (A : Fin k → Tensor) : ℝ :=
  ∫ σ, (∏ i, contract (A i) (template ℓ W a σ (p i)) / a ^ 3) *
    (∏ j, (z a : ℝ) * spinValue σ (q j)) ∂ν.val.toMeasure

/-- Each distinct pair has a coordinate difference with a nonzero limit.
Finiteness allows one threshold for all the pairs. -/
theorem IsLocalWeight.eventually_apart (hr : IsLocalWeight r W)
    {k : ℕ} {x : Config 2 k} (hx : Function.Injective x) {p : ℝ → Fin k → Site}
    (hp : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Apart (r a) (p a) := by
  unfold Apart
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne => (hne hij).elim
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (hx.ne hij)
  have hxy := (((hp i).apply_nhds d).sub ((hp j).apply_nhds d)).abs
  have hδ : 0 < |x i d - x j d| := abs_pos.mpr (sub_ne_zero.mpr hd)
  have hsmall := hr.range.const_mul 2
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually_lt hxy hδ, self_mem_nhdsWithin] with a ha ha' _
  change 0 < a at ha'
  change 2 * (a * (r a : ℝ)) < |a * (p a i d : ℝ) - a * (p a j d : ℝ)| at ha
  rw [← mul_sub, abs_mul, abs_of_pos ha', mul_left_comm 2] at ha
  refine ⟨d, ?_⟩
  exact_mod_cast (mul_lt_mul_iff_right₀ ha').mp ha

private theorem normalize_moment {k m : ℕ} (a b : ℝ) (D : Fin k → ℝ) (s : Fin m → ℝ) :
    (∏ i, D i / a ^ 3) * (∏ j, b * s j) =
      b ^ m / (a ^ 3) ^ k * ((∏ i, D i) * ∏ j, s j) := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Fin.prod_const, Fin.prod_const]
  ring

/-- No magnetic separation is needed for exact agreement. Both families
of slots may be empty. -/
theorem Matches.moving (h : Matches ν ℓ r W) (hr : IsLocalWeight r W)
    (z : ℝ → NormalizationFactor) {k m : ℕ} {x : Config 2 k}
    (hx : Function.Injective x) {p : ℝ → Fin k → Site}
    (hp : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (q : Fin m → Site) (A : Fin k → Tensor),
      weightedMoment ν z ℓ W a (p a) q A = latticeMoment ν z ℓ a (p a) q A := by
  filter_upwards [h m, hr.eventually_apart hx hp] with a ha hsep q A
  have hP : (fun σ => ∏ j, spinValue σ (q j)) ∈ spinPolynomials m :=
    Submodule.subset_span ⟨m, le_rfl, q, rfl⟩
  have he := ha k (p a) hsep A _ hP
  simp only [weightedMoment, latticeMoment, normalize_moment, integral_const_mul, he]

end StressTensor.IsingIII.Score.Sparse
end
