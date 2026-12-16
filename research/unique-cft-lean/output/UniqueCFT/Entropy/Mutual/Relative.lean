module

public import UniqueCFT.Entropy.Mutual.Definition
public import UniqueCFT.Entropy.Kosaki.Integral

/-! Relative entropy bounds independent of the matrix size.

If the first state is dominated by `C` times the reference, the quadratic
optimum is bounded by the optimum for the first state scaled by `1/C`.
Integrating gives the sharp logarithmic bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open SSA Kosaki MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ χ : Matrix ι ι ℝ} {C : ℝ}

/-- Cross entropy expressed in two spectral bases, on compatible supports. -/
def cross (D : Resolution ρ) (E : Resolution χ) : ℝ :=
  -∑ i, (∑ j, D.weight E i j) * Real.log (E.val i)

theorem cross_self (hρ : ρ.PosSemidef) :
    cross (Resolution.spectral hρ) (Resolution.spectral hρ) = entropy ρ := by
  rw [cross, entropy_eq hρ.isHermitian]
  simp_rw [Resolution.sum_row, Resolution.diagonalize, diagonal_apply_eq]
  rfl

theorem relativeEntropy_eq_cross (hρ : ρ.PosSemidef) (E : Resolution χ) (hr : ρ.trace = 1)
    (hs : ∀ i j, (Resolution.spectral hρ).weight E i j ≠ 0 → 0 < E.val i) :
    relativeEntropy ρ χ = cross (Resolution.spectral hρ) E - entropy ρ := by
  let D := Resolution.spectral hρ
  rw [relativeEntropy_eq D E hr hs, entropy_eq hρ.isHermitian]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => D.weight E i j * Real.log (D.val j))]
  simp_rw [← Finset.sum_mul, Resolution.sum_column, cross]
  rw [sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rfl

theorem relativeEntropy_nonneg (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hr : ρ.trace = 1) (hc : χ.trace = 1) : 0 ≤ relativeEntropy ρ χ :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => sub_nonneg.mpr (value_ge hρ hχ hr hc ht)

theorem relativeEntropy_le_log (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef) (hr : ρ.trace = 1)
    (hC : 0 < C) (hdom : ρ ≤ C • χ) : relativeEntropy ρ χ ≤ Real.log C := by
  have hlo : C⁻¹ • ρ ≤ χ := by
    have h := smul_le hdom (inv_nonneg.mpr hC.le)
    rwa [inv_smul_smul₀ hC.ne'] at h
  let D := Resolution.spectral hρ
  let E := Resolution.spectral hχ
  have hi := Kosaki.integrableOn D E hr (weight_support D E hdom)
  have h := setIntegral_mono_on hi (Kosaki.integrableOn_sub (inv_pos.mpr hC))
    measurableSet_Ioi fun _ ht =>
      sub_le_sub (value_le_of_lower hρ hr (inv_nonneg.mpr hC.le) hlo ht) le_rfl
  rwa [Kosaki.integral_sub (inv_pos.mpr hC), Real.log_inv, neg_neg] at h

end UniqueCFT.Entropy.Mutual
end
