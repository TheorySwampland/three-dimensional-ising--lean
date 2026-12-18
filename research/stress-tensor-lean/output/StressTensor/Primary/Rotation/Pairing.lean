module

public import StressTensor.Primary.Rotation.Integral
public import StressTensor.Local.Grid.Double.Bound
public import StressTensor.Local.Ensemble

/-! Weak cancellation against a varying spliced observation.
The density of each Gaussian mixture enters through strong estimates,
whereas its derivative needs only the Fourier test. -/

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

open Grid.Double (splice q_positive q_continuous p_eq first_law last_law)

variable {s : ℕ → ℕ} {D : ℕ → Finset Site}

theorem weighted_zero (h : IsMagneticCFTLimit ν z μ R Δ) (hA : Silent Δ A γ)
    (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hM : 0 < M) (hr : r ≤ (M:ℝ)) (hd : Support.Fits s D r)
    (T : ∀ n, Finset ↥(D n)) (w : ∀ n, E (D n) → ℝ)
    (hp : CauchyDensity (reference hD) (first hD) (last hD) (fun n => p ν (s n) (D n)))
    (hq : CauchyDensity (reference hD) (first hD) (last hD) (fun n => q ν (s n) (T n)))
    (hw : ∀ n, Continuous (w n))
    (hb : ∃ B, ∀ᶠ n in atTop, L2Bound (pure (D n)) (fun y => w n y ^ 4) B)
    (ht : CauchyFourth (reference hD) (first hD) (last hD) w) :
    Tendsto (fun n => ∫ y, doubleScore ν A γ (s n) (D n) y *
      (q ν (s n) (T n) y * w n y) ∂pure (D n)) atTop (𝓝 0) := by
  have hc (n : ℕ) : Continuous (p ν (s n) (D n)) := by
    rw [show p ν (s n) (D n) = q ν (s n) Finset.univ from funext (p_eq ν (s n))]
    exact q_continuous _ _ _
  have hn (n : ℕ) (y : E (D n)) : 0 < p ν (s n) (D n) y :=
    density_pos _ _ (prior_nonneg ν _) (prior_total ν _) _
  have hc' (n : ℕ) : Continuous (q ν (s n) (T n)) := q_continuous _ _ _
  obtain ⟨_,_,hL⟩ := law_bound ν M
  have hp' : ∀ᶠ n in atTop, MemLp (p ν (s n) (D n)) 2 (pure (D n)) := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hsn
    exact (hL _ hsn _ (hD n)).memLp.comp_measurePreserving (first_preserving _)
  obtain ⟨_,hi⟩ := Grid.Double.inverse ν hD hs (fun _ => Finset.univ)
  have he (n) : q ν (s n) (Finset.univ : Finset ↥(D n)) = p ν (s n) (D n) :=
    (funext (p_eq ν (s n))).symm
  simp only [he] at hi
  obtain ⟨_,ha⟩ := Grid.Double.high ν hD hs T
  obtain ⟨_,hb'⟩ := hb
  obtain ⟨_,hK,hS⟩ := double_bound ν A γ hs hD hM
  obtain ⟨_,hB,hb''⟩ := ensemble_bounds hK hc hn hc' hw hp' hi ha hb' hS
  exact weak_zero (first_law hD) (last_law hD) hB hb'' hp
    (ensemble_cauchy (first_law hD) (last_law hD) hc' hw ha hb' hq ht)
    (wave_zero h hA hs hD hM hr hd)

end StressTensor.Primary.Rotation
end
