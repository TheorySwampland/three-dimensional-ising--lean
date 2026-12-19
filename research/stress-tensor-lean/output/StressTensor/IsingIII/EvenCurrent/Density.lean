module

public import StressTensor.IsingIII.EvenCurrent.Change.Main
public import StressTensor.IsingIII.EvenCurrent.Variation.Main

/-! The conformal variation acts on the uncontracted tensor slots.
Combining the three components of the flux before differentiating
reduces the argument to a compactly supported scalar function. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

variable {m : ℕ} {χ : RealTest} {F : Fin 3 → Rank.Index m → Point 2 → ℝ}

def density (χ : RealTest) (F : Fin 3 → Rank.Index m → Point 2 → ℝ)
    (v : Rank.Index m) (x : Point 2) : ℝ :=
  ∑ i, F i v x * partialTest i χ x

theorem continuous_density (χ : RealTest) (hf : ∀ i v, Continuous (F i v)) (v : Rank.Index m) :
    Continuous (density χ F v) :=
  continuous_finsetSum _ fun i _ => (hf i v).mul (partialTest i χ).continuous

theorem compact_density (hχ : Odd.Cutoff χ) (F : Fin 3 → Rank.Index m → Point 2 → ℝ)
    (v : Rank.Index m) : HasCompactSupport (density χ F v) := by
  have hi (i : Fin 3) : HasCompactSupport (fun x => F i v x * partialTest i χ x) :=
    (Ward.partial_compact i hχ.compact).mul_left
  unfold density
  simp only [Fin.sum_univ_three]
  exact ((hi 0).add (hi 1)).add (hi 2)

/-- Recover the ordinary first moments by separating the flux index. -/
theorem density_first (hχ : Odd.Cutoff χ) (hf : ∀ i v, Continuous (F i v))
    (a : Fin 3) (v : Rank.Index m) :
    (∫ x : Point 2, x a * density χ F v x) =
      ∑ i, ∫ x : Point 2, F i v x * (x a * partialTest i χ x) := by
  have hi (i : Fin 3) : Integrable (fun x : Point 2 => F i v x * (x a * partialTest i χ x)) :=
    ((hf i v).mul ((continuous_apply a).mul (partialTest i χ).continuous)).integrable_of_hasCompactSupport
      (Ward.partial_compact i hχ.compact).mul_left.mul_left
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [density]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem density_weight (hχ : Odd.Cutoff χ) (hf : ∀ i v, Continuous (F i v))
    {b : Point 2} (hb : ∀ x, radius x < 1/4 → 0 < specialDenom b x) (v : Rank.Index m) :
    (∫ x, ∑ w, frameWeight b x v w * density χ F w x) =
      ∑ i, ∫ x, (∑ w, frameWeight b x v w * F i w x) * partialTest i χ x := by
  rw [← integral_finsetSum _ (fun i _ => weighted_partial_integrable hχ hb v i (F i) (hf i))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [density, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- A zero family of transformed fluxes forces symmetry between the
coordinate weight and each free slot. -/
theorem symmetry_of_weight (hχ : Odd.Cutoff χ) (hf : ∀ i v, Continuous (F i v))
    (hz : ∀ᶠ b : Point 2 in 𝓝 0, ∀ v : Rank.Index m,
      (∫ x, ∑ w, frameWeight b x v w * density χ F w x) = 0)
    (a : Fin 3) (v : Rank.Index m) (k : Fin m) :
    (∑ i, ∫ x : Point 2, F i v x * (x a * partialTest i χ x)) =
      ∑ i, ∫ x : Point 2, F i (Function.update v k a) x * (x (v k) * partialTest i χ x) := by
  rw [← density_first hχ hf, ← density_first hχ hf]
  exact flux_symmetry _ (continuous_density χ hf) (compact_density hχ F) hz a v k

end StressTensor.IsingIII.EvenCurrent
end
