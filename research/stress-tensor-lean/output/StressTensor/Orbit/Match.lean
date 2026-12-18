module

public import UniqueCFT.Lattice.Even.Wick
public import UniqueCFT.Lattice.Even.Packet
import NonzeroQFT.SelectionGibbs

/-! A pointwise covariance majorant that factorizes over labels controls
every Wick pairing by the same product. Labels can have repeated sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory UniqueCFT UniqueCFT.Sampling QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (spinCorrelation_nonneg)

variable {k : ℕ} {C : ℝ} {ι : Type} [Fintype ι]

def wickFactor (k : ℕ) (C : ℝ) : ℝ :=
  ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ _ : Equiv.Perm (PairLabel k), C ^ k

theorem wickFactor_nonneg (hC : 0 ≤ C) : 0 ≤ wickFactor k C := by
  unfold wickFactor
  positivity

private theorem prod_across_matching (w : ι → ℝ) (e : PairLabel k ≃ ι) :
    (∏ i : Fin k, C * (w (e (i,0)) * w (e (i,1)))) = C ^ k * ∏ i, w i := by
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← e.prod_comp w, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]

theorem factored_wick (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (e : PairLabel k ≃ ι) (u : ι → Site) (w : ι → ℝ)
    (hb : ∀ i j, i ≠ j → spinCorrelation ν (u j - u i) / normalization ν p a ^ 2 ≤
      C * (w i * w j)) :
    |indexedDensity ν p a u| ≤ wickFactor k C * ∏ i, w i := by
  let q := (finProdFinEquiv (m := k) (n := 2)).symm.trans e
  rw [← indexedDensity_equiv ν p a u q, indexedDensity_fin]
  refine (spinMomentDensity_wick ν p a k _).trans ?_
  have hp (i j : Fin (k * 2)) :
      0 ≤ spinCorrelation ν ((u ∘ q) j - (u ∘ q) i) / normalization ν p a ^ 2 :=
    div_nonneg (spinCorrelation_nonneg ν _) (sq_nonneg _)
  refine (pairedSum_mono hp (B := fun i j => C * (w (q i) * w (q j)))
    (fun i j hij => hb _ _ (q.injective.ne hij))).trans_eq ?_
  rw [pairedSum, wickFactor, mul_assoc, Finset.sum_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  exact prod_across_matching w ((π.trans finProdFinEquiv).trans q)

end StressTensor.Orbit
end
