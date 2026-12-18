module

public import StressTensor.Local.Grid.Double.Convergence
public import StressTensor.Local.Grid.Double.Bound

/-! Cauchy convergence in the common physical Gaussian realization for
the two-report spliced density.  The original one-report model is the
case where all sites choose the first channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Affine (Space signal prior strength)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

variable {s : ℕ → ℕ} {M : ℕ} {D : ℕ → Finset Site}
    {T : ∀ n, Finset ↥(D n)} {A B : Set (Point 2)}
    {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ W Δ) (hD : ∀ n, D n ⊆ Box (s n) M)
    (hs : Tendsto s atTop atTop) (hd : StableAlong s D A)
    (hT : StableAlong s (fun n => active (T n)) B)

include h hs hd hT

theorem q_cauchy :
    CauchyDensity (reference hD) (first hD) (last hD) (fun n => q ν (s n) (T n)) := by
  apply CauchyDensity.of_pair
  intro a b ha hb
  obtain ⟨K,hK,h₀⟩ := amplified.{0} ν M 2
  simp only [first,last,spliced,Mixture.density_readProjection]
  refine limL2Bound_zero (fun n => prior ν (D (a n))) (fun n => prior ν (D (b n)))
    (fun n => left hD (a n) (b n) ∘ splice (T (a n)) ∘
      signal (D (a n)) (strength ν (s (a n))))
    (fun n => right hD (a n) (b n) ∘ splice (T (b n)) ∘
      signal (D (b n)) (strength ν (s (b n))))
    (fun n => stdOrthonormalBasis ℝ (Common hD (a n) (b n)))
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    one_lt_two hK.le ?_ ?_
  · filter_upwards [(hs.comp ha).eventually (eventually_gt_atTop 0),
      (hs.comp hb).eventually (eventually_gt_atTop 0)] with n h₁ h₂
    exact ⟨h₀ _ h₁ (hD (a n)) ((left hD (a n) (b n)).comp (splice (T (a n)))),
      h₀ _ h₂ (hD (b n)) ((right hD (a n) (b n)).comp (splice (T (b n))))⟩
  intro k
  refine (marked_distance h hD hs hd hT k ha hb).congr' ?_
  filter_upwards [(hs.comp ha).eventually (eventually_gt_atTop 0),
    (hs.comp hb).eventually (eventually_gt_atTop 0)] with n h₁ h₂
  exact (distance (hD (a n)) (hD (b n)) h₁ h₂ (J := left hD (a n) (b n))
    (J' := right hD (a n) (b n)) (fun _ _ => rfl) ν _ _ _ k).symm

omit h hs hd hT in
theorem active_univ (D : Finset Site) : active (D := D) Finset.univ = D := by
  ext i
  simp only [active,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => h ▸ j.property, fun h => ⟨⟨i,h⟩,rfl⟩⟩

omit hT in
theorem p_cauchy :
    CauchyDensity (reference hD) (first hD) (last hD) (fun n => p ν (s n) (D n)) := by
  have h₀ : StableAlong s (fun n => active (D := D n) Finset.univ) A := by
    simpa only [active_univ] using hd
  rw [show (fun n => p ν (s n) (D n)) = (fun n => q ν (s n) (D := D n) Finset.univ) from
    funext fun _ => funext (p_eq _ _)]
  exact q_cauchy h hD hs hd h₀

end StressTensor.Local.Grid.Double
