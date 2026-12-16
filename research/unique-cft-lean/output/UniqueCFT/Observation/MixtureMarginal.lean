module

public import UniqueCFT.Observation.Mixture
public import UniqueCFT.Observation.Entropy.Moment

/-! Grouping finite states by a common readout, and passing a Gaussian
second moment bound to a limit of finite probability vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- The finite marginal through a deterministic restriction of the state. -/
def pushMass (p : Ω → ℝ) (R : Ω → Ω') (i : Ω') : ℝ :=
  ∑ j, p j * (if R j = i then 1 else 0)

variable (p : Ω → ℝ) (R : Ω → Ω')

theorem sum_pushMass_mul (F : Ω' → ℝ) :
    (∑ i, pushMass p R i * F i) = ∑ j, p j * F (R j) := by
  unfold pushMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_ite, ite_mul]

omit [Fintype Ω'] in
theorem pushMass_nonneg (hp : ∀ j, 0 ≤ p j) (i : Ω') : 0 ≤ pushMass p R i := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (by split <;> simp)

theorem pushMass_sum (h1 : ∑ j, p j = 1) : ∑ i, pushMass p R i = 1 := by
  simpa only [mul_one, h1] using sum_pushMass_mul p R (fun _ => 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem density_pushMass (S : Ω' → E) :
    density (pushMass p R) S = density p (S ∘ R) :=
  funext fun y => sum_pushMass_mul p R (fun i => Gaussian.kernel (S i) y)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} {q : ι → Ω → ℝ}

theorem tendsto_integral_density_sq (S : Ω → E)
    (h : ∀ j, Tendsto (fun i => q i j) l (𝓝 (p j))) :
    Tendsto (fun i => ∫ y, density (q i) S y ^ 2 ∂stdGaussian E) l
      (𝓝 (∫ y, density p S y ^ 2 ∂stdGaussian E)) := by
  simp only [integral_density_sq, overlap]
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    ((h j).mul (h k)).mul_const _

theorem rpowBound_two_of_tendsto [l.NeBot] (S : Ω → E) {K : ℝ}
    (h : ∀ j, Tendsto (fun i => q i j) l (𝓝 (p j)))
    (hb : ∀ᶠ i in l, RpowBound (stdGaussian E) (density (q i) S) 2 K) :
    RpowBound (stdGaussian E) (density p S) 2 K := by
  constructor
  · simp only [Real.rpow_two]
    exact integrable_density_sq p S
  · simp only [Real.rpow_two]
    refine le_of_tendsto (tendsto_integral_density_sq p S h) ?_
    exact hb.mono fun _ hi => by simpa only [Real.rpow_two] using hi.integral_le

end UniqueCFT.Observation.Mixture
end
