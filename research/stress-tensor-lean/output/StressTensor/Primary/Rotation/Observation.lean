module

public import StressTensor.Primary.Rotation.Pairing
public import StressTensor.Local.Embedding.Probe
public import StressTensor.Local.Remote.Joint
public import StressTensor.Affine.Translation.Subsequence

/-! Cancellation in the physical two-noise experiment. All magnetic
tests are read on the full first report, with no restriction on their
locations relative to one another or to the moving mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ r : ℝ} {M : ℕ} {f : RealTest} {A : Tensor}

open Grid.Double (E H U lift Common left right first last reference pure p q)

open Grid.Double (splice)
open Translation (weights)

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} {a : ℕ → ℝ} {h : ℝ}
    {X Y : Set (Point 2)} {m : ℕ}

theorem observed_zero (hc : IsMagneticCFTLimit ν z μ R Δ) (hA : Silent Δ A γ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (hs : Tendsto s atTop atTop) (hh : 0 < h)
    (ht : Tendsto (fun n => a n * (s n:ℝ)) atTop (𝓝 h))
    (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hM : 0 < M) (hr : r ≤ (M:ℝ)) (hd : Support.Fits s D r)
    (hX : Grid.StableAlong s D X) (T : ∀ n, Finset ↥(D n))
    (hY : Grid.StableAlong s (fun n => (T n).image Subtype.val) Y)
    (hp : CauchyDensity (reference hD) (first hD) (last hD) (fun n => p ν (s n) (D n)))
    (hq : CauchyDensity (reference hD) (first hD) (last hD) (fun n => q ν (s n) (T n)))
    (f : Fin m → RealTest) :
    Tendsto (fun n => ∫ σ, ∫ w, response ν A γ (s n) (D n)
      (report (D n) (strength ν (s n)) (T n) σ w) *
      Ward.observed (D n) (strength ν (s n)) (weights z (a n) f) σ w
      ∂Ward.noise (D n) ∂ν.val.toMeasure) atTop (𝓝 0) := by
  let g (n : ℕ) (i : Fin m) := Ward.probe (D n) (strength ν (s n)) z (a n) (f i)
  let G (n : ℕ) := splice (T n) ∘ g n
  have ht' (i : Fin m) : ∃ v : H, Tendsto (fun n => lift (hD n) (G n i)) atTop (𝓝 v) :=
    Embedding.tendsto_double hc ha hs hh ht hD hX T hY (f i)
  obtain ⟨hw,hb,hj⟩ := Remote.polynomial_family (fun n => lift (hD n)) G ht'
  refine (weighted_zero hc hA hs hD hM hr hd T _ hp hq hw hb hj).congr ?_
  intro n
  have hw' := Ward.polynomial_wick (g n) Finset.univ
  have he := integral_spliced (T n) ν (s n) A γ (Ward.polynomial (g n) Finset.univ)
    hw'.cont.measurable hw'.l2
  simp only [Remote.polynomial_read] at he
  exact he.symm

end StressTensor.Primary.Rotation
end
