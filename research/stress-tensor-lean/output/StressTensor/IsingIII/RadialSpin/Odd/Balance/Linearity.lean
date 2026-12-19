module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity

/-! Subtracting and summing compact test functions in a current flux.
Continuity of the weight is enough because the derivative of each test
has compact support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {d : ℝ} {J : Odd.Field μ} {χ ψ : RealTest} {w : Point 2 → ℝ}

theorem moment_zero_test (d : ℝ) (J : Odd.Field μ) (s : ℝ) (F G : Ambient μ)
    (w : Point 2 → ℝ) (j : Fin 3) : moment hμ hs d J s 0 F G w j = 0 := by
  simp [moment, partialTest]

theorem rotation_zero_test (d : ℝ) (J : Odd.Field μ) (s : ℝ) (F G : Ambient μ)
    (i j : Fin 3) : Odd.rotation hμ hs d J s 0 F G i j = 0 := by
  rw [Odd.rotation, moment_zero_test, moment_zero_test, sub_zero]

theorem flux_integrable {u : Space μ} (hu : Mode hs d u) (s : ℝ)
    (hc : HasCompactSupport ⇑χ) (F G : Ambient μ) (hw : Continuous w) (i : Fin 3) :
    Integrable (fun x => Odd.bind (insertAt hμ hs d u x s) F G * (w x * partialTest i χ x))
      volume :=
  Continuous.integrable_of_hasCompactSupport
    ((bind_insert_continuous hμ hs hu s F G).mul (hw.mul (partialTest i χ).continuous))
    (Ward.partial_compact i hc).mul_left.mul_left

theorem moment_sub (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hc : HasCompactSupport ⇑χ) (hc' : HasCompactSupport ⇑ψ)
    (F G : Ambient μ) (hw : Continuous w) (j : Fin 3) :
    moment hμ hs d J s (χ - ψ) F G w j =
      moment hμ hs d J s χ F G w j - moment hμ hs d J s ψ F G w j := by
  unfold moment
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [partialTest, map_sub, sub_apply, mul_sub]
  exact integral_sub (flux_integrable hμ hs (hJ i j) s hc F G hw i)
    (flux_integrable hμ hs (hJ i j) s hc' F G hw i)

theorem rotation_sub (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hc : HasCompactSupport ⇑χ) (hc' : HasCompactSupport ⇑ψ)
    (F G : Ambient μ) (i j : Fin 3) :
    Odd.rotation hμ hs d J s (χ - ψ) F G i j =
      Odd.rotation hμ hs d J s χ F G i j - Odd.rotation hμ hs d J s ψ F G i j := by
  unfold Odd.rotation
  rw [moment_sub hμ hs hJ s hc hc' F G (continuous_apply i),
    moment_sub hμ hs hJ s hc hc' F G (continuous_apply j), sub_sub_sub_comm]

variable {ι : Type*}

theorem moment_sum (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ) (S : Finset ι)
    (f : ι → RealTest) (hc : ∀ k ∈ S, HasCompactSupport ⇑(f k))
    (F G : Ambient μ) (hw : Continuous w) (j : Fin 3) :
    moment hμ hs d J s (∑ k ∈ S, f k) F G w j =
      ∑ k ∈ S, moment hμ hs d J s (f k) F G w j := by
  unfold moment
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [partialTest, map_sum, sum_apply, Finset.mul_sum]
  exact integral_finsetSum S (fun k hk => flux_integrable hμ hs (hJ i j) s (hc k hk) F G hw i)

theorem rotation_sum (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ) (S : Finset ι)
    (f : ι → RealTest) (hc : ∀ k ∈ S, HasCompactSupport ⇑(f k))
    (F G : Ambient μ) (i j : Fin 3) :
    Odd.rotation hμ hs d J s (∑ k ∈ S, f k) F G i j =
      ∑ k ∈ S, Odd.rotation hμ hs d J s (f k) F G i j := by
  unfold Odd.rotation
  rw [moment_sum hμ hs hJ s S f hc F G (continuous_apply i),
    moment_sum hμ hs hJ s S f hc F G (continuous_apply j), Finset.sum_sub_distrib]

end StressTensor.IsingIII.RadialSpin.Odd
end
