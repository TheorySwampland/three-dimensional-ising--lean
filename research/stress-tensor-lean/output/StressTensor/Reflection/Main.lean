module

public import StressTensor.Reflection.Word
import NonzeroQFT.ReflectionSplit
import NonGaussianQFT.Sliding.Pairing

/-! Joint reflection positivity from separated lattice limits.
All lengths in a finite linear combination use the same Gibbs measure
and the same lattice mesh. The empty word is included. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (timeMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding (Observable)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}

namespace Reflection

/-- Dependence on the open positive half of the lattice. -/
def Supported (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ) (w : PositiveWord) : Prop :=
  ∀ σ τ, (∀ x : Site, 0 < x 0 → σ x = τ x) → word z ℓ a w σ = word z ℓ a w τ

private def observable {a : ℝ} {w : PositiveWord} (h : Supported z ℓ a w)
    (c : ℝ) : Observable timeMirror where
  obs σ := c * word z ℓ a w σ
  cont := continuous_const.mul (continuous_word z ℓ a w)
  depends σ τ he := congrArg (c * ·) (h σ τ he)

private theorem observable_pair (ν : CriticalState) {a : ℝ} {u v : PositiveWord}
    (hu : Supported z ℓ a u) (hv : Supported z ℓ a v) (c d : ℝ) :
    Observable.pair ν (observable hu c) (observable hv d) =
      c * d * pair ν z ℓ a u v := by
  unfold Observable.pair pair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change c * word z ℓ a u (σ ∘ mirror) * (d * word z ℓ a v σ) =
    c * d * (word z ℓ a u (σ ∘ mirror) * word z ℓ a v σ)
  ring

theorem pair_symmetric (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (u v : PositiveWord) : ∀ᶠ a in 𝓝[>] (0 : ℝ), pair ν z ℓ a u v = pair ν z ℓ a v u := by
  filter_upwards [positive_word z ℓ u, positive_word z ℓ v] with a hu hv
  have hs := Observable.pair_comm ν (observable (show Supported z ℓ a u from hu) 1)
    (observable (show Supported z ℓ a v from hv) 1)
  simpa only [observable_pair ν, one_mul] using hs

/-- Gram inequality on all sufficiently fine meshes. The threshold
is chosen jointly for the finitely many words and all their stencils. -/
theorem lattice_nonnegative (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    {n : ℕ} (w : Fin n → PositiveWord) (c : Fin n → ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * pair ν z ℓ a (w i) (w j) := by
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, Supported z ℓ a (w i) :=
    eventually_all.mpr fun i => positive_word z ℓ (w i)
  filter_upwards [hp] with a ha
  let A := fun i => observable (ha i) (c i)
  have h := Observable.pair_nonneg ν (Observable.sum Finset.univ A)
  rw [Observable.pair_sum ν Finset.univ A A] at h
  simpa only [A, observable_pair ν] using h

end Reflection

theorem reflected_pairing_comm (h : HasSeparatedLimit ν z ℓ K) (u v : PositiveWord) :
    reflectedPairing K u v = reflectedPairing K v u :=
  tendsto_nhds_unique
    ((Reflection.pair_limit h u v).congr' (Reflection.pair_symmetric ν z ℓ u v))
    (Reflection.pair_limit h v u)

/-- Joint reflection positivity at all separated positive-time insertions,
with real coefficients and arbitrary mixtures of stress and spin words. -/
theorem jointly_reflection_positive (h : HasSeparatedLimit ν z ℓ K) :
    IsJointlyReflectionPositive K := by
  intro n w c
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (Reflection.pair_limit h (w i) (w j)).const_mul (c i * c j))
    (Reflection.lattice_nonnegative ν z ℓ w c)

end StressTensor
end
