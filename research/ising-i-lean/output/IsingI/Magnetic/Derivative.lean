module

public import IsingI.PositiveCurrent.Basic
public import NonGaussianQFT.Deletion.DSSVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! First variation of the magnetization on the finite graph, at every real field. -/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent DSS
open scoped Classical

section Gibbs
variable {V : Type*} [Fintype V] (J : V → V → ℝ) (f : V → ℝ)

private theorem hasDerivAt_mass (σ : V → Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mass J (s • f) σ) (mass J (t • f) σ * fieldEnergy f σ) t := by
  apply HasDerivAt.exp
  have h (i : V) : HasDerivAt (fun s : ℝ => (s • f) i * sgn (σ i)) (f i * sgn (σ i)) t := by
    exact (((hasDerivAt_id' t).mul_const (f i)).mul_const (sgn (σ i))).congr_deriv (by simp)
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).const_add _

private theorem average_mul_energy (h : V → ℝ) (F : (V → Bool) → ℝ) :
    average J h (fun σ => F σ * fieldEnergy f σ) =
      ∑ i, f i * average J h (fun σ => F σ * sgn (σ i)) := by
  simp only [average, fieldEnergy, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- A directional derivative of a single spin expectation. -/
theorem hasDerivAt_mean (i : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean J (s • f) i)
      (∑ j, f j * (correlation J (t • f) i j -
        mean J (t • f) i * mean J (t • f) j)) t := by
  have hZ : HasDerivAt (fun s : ℝ => part J (s • f))
      (∑ σ, mass J (t • f) σ * fieldEnergy f σ) t :=
    HasDerivAt.fun_sum (fun σ _ => hasDerivAt_mass J f σ t)
  have hN : HasDerivAt (fun s : ℝ => ∑ σ, mass J (s • f) σ * sgn (σ i))
      (∑ σ, mass J (t • f) σ * (sgn (σ i) * fieldEnergy f σ)) t := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    exact ((hasDerivAt_mass J f σ t).mul_const (sgn (σ i))).congr_deriv (by ring)
  have hY : average J (t • f) (fieldEnergy f) = ∑ j, f j * mean J (t • f) j := by
    simpa only [one_mul, mean] using average_mul_energy J f (t • f) (fun _ => 1)
  have he :
      (∑ j, f j * (correlation J (t • f) i j -
          mean J (t • f) i * mean J (t • f) j)) =
        average J (t • f) (fun σ => sgn (σ i) * fieldEnergy f σ) -
          mean J (t • f) i * average J (t • f) (fieldEnergy f) := by
    rw [average_mul_energy, hY]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, correlation,
      mul_left_comm (f _) (mean _ _ _)]
  rw [he]
  have hz := part_pos J (t • f)
  apply (hN.fun_div hZ hz.ne').congr_deriv
  simp only [mean, average]
  field_simp

end Gibbs

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (g : Graph V E) (f : V → ℝ)

/-- The field derivative is the source-weighted sum of the truncated covariance. -/
theorem hasDerivAt_fieldMean (t : ℝ) :
    HasDerivAt (g.fieldMean f) (bilinearSum Finset.univ f (g.fieldCov f t)) t := by
  apply (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_mean g.fieldCoupling f i t).const_mul (f i))).congr_deriv
  simp only [bilinearSum, Graph.fieldCov, Finset.mul_sum, mul_assoc]
  rfl

theorem fieldMean_zero : g.fieldMean f 0 = 0 := by
  simp only [Graph.fieldMean, zero_mul, show (fun _ : V => (0 : ℝ)) = 0 from rfl,
    mean_zero, mul_zero, Finset.sum_const_zero]

end IsingI.Magnetic
end
