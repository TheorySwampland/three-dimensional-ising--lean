module

public import UniqueCFT.Observation.Entropy.Comparison
public import UniqueCFT.Observation.MixtureInverse

/-! A single fixed signal amplification supplies both the geometric
tail of the moment series and the pure-noise log moments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type*} {l : Filter ι} {E Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]

/-- Fixed-domain likelihood comparison under a possibly different input.
One amplified second moment suffices per model. There is no condition
on independence of the endpoint signals. -/
theorem limL2Bound_log_zero_of_amplification (p : ∀ i, Ω i → ℝ) (q : ∀ i, Ω' i → ℝ)
    (S : ∀ i, Ω i → E i) (T : ∀ i, Ω' i → E i)
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (E i))
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∀ i, ∑ j, p i j = 1)
    (hq : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i, ∑ j, q i j = 1)
    {K G : ℝ} {g : ∀ i, E i → ℝ} (hK : 0 ≤ K)
    (hamp : ∀ᶠ i in l,
      RpowBound (stdGaussian (E i)) (density (p i) (fun j => amplification 1 • S i j)) 2 K ∧
      RpowBound (stdGaussian (E i)) (density (q i) (fun j => amplification 1 • T i j)) 2 K)
    (ho : ∀ n, Tendsto (fun i => momentDistanceSq (p i) (q i) (S i) (T i) (b i) n) l (𝓝 0))
    (hg : ∀ᶠ i in l, IsDensity (stdGaussian (E i)) (g i))
    (hG : ∀ᶠ i in l, RpowBound (stdGaussian (E i)) (g i) 2 G) :
    LimL2Bound l (fun i => densityMeasure (stdGaussian (E i)) (g i))
      (fun i y => Real.log (density (q i) (T i) y) - Real.log (density (p i) (S i) y)) 0 :=
  limL2Bound_log_zero p q S T b hp hp1 hq hq1 (amplification_gt_one zero_lt_one) hK hamp ho
    (hamp.mono fun i h => AbsMomentBound.log_of_inverse
      (isDensity (p i) (S i) (hp i) (hp1 i))
      (rpowBound_inv_of_amplified (p i) (S i) (hp i) (hp1 i) h.1) 6)
    (hamp.mono fun i h => AbsMomentBound.log_of_inverse
      (isDensity (q i) (T i) (hq i) (hq1 i))
      (rpowBound_inv_of_amplified (q i) (T i) (hq i) (hq1 i) h.2) 6)
    hg hG

end UniqueCFT.Observation.Mixture
end
