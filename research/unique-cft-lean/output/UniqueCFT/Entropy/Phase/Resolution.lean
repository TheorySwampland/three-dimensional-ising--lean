module

public import UniqueCFT.Entropy.Phase.Stationary
public import UniqueCFT.Entropy.Phase.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint and reference spectral vectors

The logarithm on rows of zero overlap is arbitrary. Every formula is
multiplied by the corresponding vector or its squared norm.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [Fintype ι] [Fintype κ]
    (R : Spectrum M ι) (S : Spectrum M κ) (Ω : H)

def vector (z : ι × κ) : H := (S.ray z.2).p ((R.ray z.1).p Ω)

def logDiff (d : κ → ℝ) (z : ι × κ) : ℝ := d z.2 - Real.log (R.weights Ω z.1)

theorem sum_vector : ∑ z, R.vector S Ω z = Ω := by
  rw [Fintype.sum_prod_type]
  simp only [vector, ← sum_apply, S.total, R.total, one_apply_eq_self]

variable {R Ω}

theorem Diagonal.mass (hR : R.Diagonal Ω) (hΩ : ‖Ω‖ = 1) :
    ∑ z, ‖R.vector S Ω z‖^2 = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, R.overlap S Ω i j) = 1
  simp only [hR.row, R.sum_weights hΩ]

theorem Diagonal.log_sum (hR : R.Diagonal Ω) (d : κ → ℝ) :
    ∑ z, R.logDiff Ω d z * ‖R.vector S Ω z‖^2 =
      (∑ j, S.weights Ω j * d j) - ∑ i, R.weights Ω i * Real.log (R.weights Ω i) := by
  rw [Fintype.sum_prod_type]
  change ∑ i, ∑ j, (d j - Real.log (R.weights Ω i)) * R.overlap S Ω i j = _
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => d j * R.overlap S Ω i j)]
  simp only [← Finset.mul_sum, hR.row, hR.column]
  simp only [mul_comm]

variable {w d : κ → ℝ} {t : ℝ}

/-- The active ratios are exactly those seen by the logarithmic
resolvent. This formulation does not divide by any zero weight. -/
theorem Diagonal.ratio (hR : R.Diagonal Ω)
    (hd : ∀ j, 0 < S.weights Ω j → Real.exp (d j) = w j)
    (ht : 0 < t) (i : ι) (j : κ) (h : R.overlap S Ω i j ≠ 0) :
    t / (t + Real.exp (R.logDiff Ω d (i,j))) =
      t * (R.weights Ω i / (w j + t * R.weights Ω i)) := by
  obtain ⟨hp,hq⟩ := hR.positive S h
  have hw : 0 < w j := (hd j hq) ▸ Real.exp_pos _
  rw [logDiff, Real.exp_sub, hd j hq, Real.exp_log hp]
  field_simp
  ring

theorem Diagonal.resolvent_vector (hR : R.Diagonal Ω)
    (hd : ∀ j, 0 < S.weights Ω j → Real.exp (d j) = w j) (ht : 0 < t) :
    (∑ z, (t / (t + Real.exp (R.logDiff Ω d z))) • R.vector S Ω z) =
      t • (star (R.optimum S w Ω t) Ω) := by
  rw [Fintype.sum_prod_type]
  simp only [optimum, star_sum, star_smul, star_mul, Ray.self, sum_apply,
    smul_apply, Complex.coe_smul, Finset.smul_sum,
    mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R.overlap S Ω i j = 0
  · have hz : (S.ray j).p ((R.ray i).p Ω) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    rw [vector, hz, smul_zero, smul_zero, smul_zero]
  · rw [hR.ratio S hd ht _ _ h, mul_smul]
    rfl

theorem Diagonal.resolvent_scalar (hR : R.Diagonal Ω)
    (hd : ∀ j, 0 < S.weights Ω j → Real.exp (d j) = w j) (ht : 0 < t) :
    (∑ z, t / (t + Real.exp (R.logDiff Ω d z)) * ‖R.vector S Ω z‖^2) =
      t * (expect Ω (star (R.optimum S w Ω t))).re := by
  rw [Fintype.sum_prod_type, optimum_value R S w hR t]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * R.overlap S Ω i j = _
  by_cases h : R.overlap S Ω i j = 0
  · simp [h]
  · rw [hR.ratio S hd ht _ _ h]
    ring

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
