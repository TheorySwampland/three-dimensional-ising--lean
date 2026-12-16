module

public import UniqueCFT.Observation.Entropy.Global
public import UniqueCFT.Observation.Entropy.Reveal
public import UniqueCFT.Observation.MixtureGlobal
import Mathlib.Tactic.Ring

/-! Whole-domain comparison of two finite mixtures under an arbitrary
input law. The log sixth moments are available by revealing finitely
many fresh pieces and controlling the first inverse moment on each. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type*} {l : Filter ι}

section Contrast

variable {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {Γ : ∀ i, Measure (Y i)}
  {u v u' v' : ∀ i, Y i → ℝ}

/-- Changing both signs of a log contrast by vanishing L² terms costs
a vanishing L² error, with no independence requirement. -/
theorem LimL2Bound.contrast_zero
    (hu : LimL2Bound l Γ (fun i x => u i x - u' i x) 0)
    (hv : LimL2Bound l Γ (fun i x => v i x - v' i x) 0) :
    LimL2Bound l Γ (fun i x => (u i x - v i x) - (u' i x - v' i x)) 0 := by
  have he := hu.sub hv
  rw [zero_add] at he
  exact he.congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring)

end Contrast

namespace Mixture

variable {E Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]

/-- A fixed bounded domain. The posterior model used in the likelihood
may be different from the model generating the input density g. -/
theorem limL2Bound_log_zero (p : ∀ i, Ω i → ℝ) (q : ∀ i, Ω' i → ℝ)
    (S : ∀ i, Ω i → E i) (T : ∀ i, Ω' i → E i)
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (E i))
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∀ i, ∑ j, p i j = 1)
    (hq : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i, ∑ j, q i j = 1)
    {K t A B G : ℝ} {g : ∀ i, E i → ℝ} (ht : 1 < t) (hK : 0 ≤ K)
    (hamp : ∀ᶠ i in l, RpowBound (stdGaussian (E i)) (density (p i) (fun j => t • S i j)) 2 K ∧
      RpowBound (stdGaussian (E i)) (density (q i) (fun j => t • T i j)) 2 K)
    (ho : ∀ n, Tendsto (fun i => momentDistanceSq (p i) (q i) (S i) (T i) (b i) n) l (𝓝 0))
    (hS : ∀ᶠ i in l, AbsMomentBound (stdGaussian (E i))
      (fun x => Real.log (density (p i) (S i) x)) 6 A)
    (hT : ∀ᶠ i in l, AbsMomentBound (stdGaussian (E i))
      (fun x => Real.log (density (q i) (T i) x)) 6 B)
    (hg : ∀ᶠ i in l, IsDensity (stdGaussian (E i)) (g i))
    (hG : ∀ᶠ i in l, RpowBound (stdGaussian (E i)) (g i) 2 G) :
    LimL2Bound l (fun i => densityMeasure (stdGaussian (E i)) (g i))
      (fun i y => Real.log (density (q i) (T i) y) - Real.log (density (p i) (S i) y)) 0 :=
  (limL2Bound_zero p q S T b hp hp1 hq hq1 ht hK hamp ho).global_log_zero
    (Eventually.of_forall fun i => isDensity (p i) (S i) (hp i) (hp1 i))
    (Eventually.of_forall fun i => isDensity (q i) (T i) (hq i) (hq1 i))
    hg hS hT hG

end Mixture
end UniqueCFT.Observation
end
