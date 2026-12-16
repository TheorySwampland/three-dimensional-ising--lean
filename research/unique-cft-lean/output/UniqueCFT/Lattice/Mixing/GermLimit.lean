module

public import UniqueCFT.Lattice.Transfer.Slot
public import UniqueCFT.Lattice.Observation.SignalMarginal
public import UniqueCFT.Observation.MixtureConditional

/-!
# Thermodynamic transfer of signed posterior products

The sites of a finite report and the supports of its two tests are fixed
before exhausting the lattice. First group the free spins by their common
restriction, then pass to the limiting prior on this fixed finite set.
Zero masses in the limiting prior cause no loss.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter MeasureTheory ProbabilityTheory Entropy QFTModel.Ising3D
open Entropy.Transfer (sum_pattern)
open Mixing (extendSpin)
open Observation Mixture
open scoped Topology

variable {X Y E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

theorem posteriorProduct_pushMass (p : Y → ℝ) (z : Y → X) (S : X → E) (u v : X → ℝ) :
    Sharp.posteriorProduct (pushMass p z) S u v =
      Sharp.posteriorProduct p (S ∘ z) (u ∘ z) (v ∘ z) := by
  have hw (f : X → ℝ) : density (pushMass p z * f) S = density (p * (f ∘ z)) (S ∘ z) := by
    funext y
    simp only [density, Pi.mul_apply, Function.comp_apply, mul_assoc]
    exact sum_pushMass_mul p z (fun i => f i * Gaussian.kernel (S i) y)
  funext y
  rw [Sharp.posteriorProduct, hw, hw, density_pushMass]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed signals and arbitrary real tests give a continuous posterior
pairing on the entire probability simplex. -/
theorem tendsto_integral_posteriorProduct {q : ℕ → X → ℝ} {p : X → ℝ}
    (hq : ∀ n x, 0 ≤ q n x) (hq1 : ∀ n, ∑ x, q n x = 1)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (h : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x)))
    (S : X → E) (u v : X → ℝ) :
    Tendsto (fun n => ∫ y, Sharp.posteriorProduct (q n) S u v y ∂stdGaussian E) atTop
      (𝓝 (∫ y, Sharp.posteriorProduct p S u v y ∂stdGaussian E)) := by
  let M (f : X → ℝ) := ∑ i, |f i|
  have hb (f : X → ℝ) (i : X) : |f i| ≤ M f :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  have hm (f : X → ℝ) : 0 ≤ M f := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply tendsto_integral_of_dominated_convergence
    (fun y => density (fun _ => 1) S y * M u * M v)
  · intro n
    have he : Measurable (Sharp.posteriorProduct (q n) S u v) :=
      ((continuous_density _ _).measurable.mul (continuous_density _ _).measurable).div
        (continuous_density _ _).measurable
    exact he.aestronglyMeasurable
  · exact ((integrable_density (fun _ => 1) S).mul_const (M u)).mul_const (M v)
  · intro n
    refine Eventually.of_forall fun y => ?_
    rw [Sharp.posteriorProduct_eq (hq n) (hq1 n), Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (density_pos _ S (hq n) (hq1 n) y)]
    have hd := density_le_unitWeights _ S (hq n) (hq1 n) y
    have hd' := (density_pos _ S (hq n) (hq1 n) y).le.trans hd
    exact mul_le_mul (mul_le_mul hd (abs_mean_le _ S u (hq n) (hq1 n) (hb u) y)
      (abs_nonneg _) hd') (abs_mean_le _ S v (hq n) (hq1 n) (hb v) y)
        (abs_nonneg _) (mul_nonneg hd' (hm u))
  · refine Eventually.of_forall fun y => ?_
    have ht (f : X → ℝ) :
        Tendsto (fun n => density (q n * f) S y) atTop (𝓝 (density (p * f) S y)) :=
      tendsto_finsetSum _ fun i _ => ((h i).mul_const (f i)).mul_const _
    exact ((ht u).mul (ht v)).div (tendsto_finsetSum _ fun i _ => (h i).mul_const _)
      (density_pos _ S hp hp1 y).ne'

/-- The fixed record extracted from a free box. -/
def boxRead (n : ℕ) (R : Finset Site) (σ : ↥(box n) → Bool) : Pattern R :=
  readPattern R (extendSpin (box n) σ)

theorem tendsto_atom (ν : CriticalState) (R : Finset Site) (x : Pattern R) :
    Tendsto (fun n => pushMass (Gibbs.gridPrior (box n)) (boxRead n R) x)
      atTop (𝓝 (atom ν R x)) := by
  have he : cylinder x = {σ : SpinConfiguration | ∀ i : ↥R, σ i.val = x i} := by
    ext σ
    exact funext_iff
  rw [atom, he]
  exact Gibbs.tendsto_boxMarginal ν R x

/-- Transfer the signed report estimate to the genuine critical prior.
No positivity of individual spin atoms is assumed. -/
theorem atom_gap_of_eventually (ν : CriticalState) (R : Finset Site)
    (S : Pattern R → E) (u v : Pattern R → ℝ) {ε : ℝ}
    (h : ∀ᶠ n in atTop,
      |(∑ σ, Gibbs.gridPrior (box n) σ * u (boxRead n R σ) * v (boxRead n R σ)) -
        ∫ y, Sharp.posteriorProduct (Gibbs.gridPrior (box n)) (S ∘ boxRead n R)
          (u ∘ boxRead n R) (v ∘ boxRead n R) y ∂stdGaussian E| ≤ ε) :
    |(∑ x, atom ν R x * u x * v x) -
      ∫ y, Sharp.posteriorProduct (atom ν R) S u v y ∂stdGaussian E| ≤ ε := by
  let q (n : ℕ) := pushMass (Gibbs.gridPrior (box n)) (boxRead n R)
  have hp (n : ℕ) : ∀ x, 0 ≤ q n x :=
    pushMass_nonneg _ _ (Gibbs.gridPrior_nonneg (box n))
  have hp1 (n : ℕ) : ∑ x, q n x = 1 := pushMass_sum _ _ (Gibbs.gridPrior_sum (box n))
  have ht := tendsto_integral_posteriorProduct (p := atom ν R) hp hp1
    (fun _ => measureReal_nonneg) (sum_pattern ν.val R) (tendsto_atom ν R) S u v
  have hu : Tendsto (fun n => ∑ x, q n x * u x * v x) atTop
      (𝓝 (∑ x, atom ν R x * u x * v x)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_atom ν R i).mul_const (u i)).mul_const (v i)
  apply le_of_tendsto (hu.sub ht).abs
  filter_upwards [h] with n hn
  have he := sum_pushMass_mul (Gibbs.gridPrior (box n)) (boxRead n R) (fun i => u i * v i)
  simp only [← mul_assoc] at he
  simpa only [q, he, posteriorProduct_pushMass] using hn

end UniqueCFT.Transfer
end
