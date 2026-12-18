module

public import StressTensor.Affine.Signal
public import UniqueCFT.Observation.SignalSubgaussian
public import UniqueCFT.Field.MomentDeterminationBound
public import UniqueCFT.Lattice.Sharp.WindowMoment
import UniqueCFT.Lattice.Mixing.Parity
import NonzeroQFT.InsertionFiniteWick

/-! A scalar proxy for signed local spin readings. Use the exact second
moment of any positive coefficient envelope. The law here is the actual
critical free state, pushed to the same finite halo as the score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT UniqueCFT.Entropy UniqueCFT.Mixing UniqueCFT.Observation.Signal
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (abs_integral_prod_spin_smear_le_wick)

variable (ν : CriticalState) {D T : Finset Site} {w W : Site → ℝ} {a : ℝ}

def smear (T : Finset Site) (w : Site → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∑ i ∈ T, w i * spinValue σ i

theorem smear_local (T : Finset Site) (w : Site → ℝ) : SpinLocal T (smear T w) := by
  intro σ τ he
  exact Finset.sum_congr rfl fun i hi => by simp [spinValue, he i hi]

theorem smear_pow_odd (T : Finset Site) (w : Site → ℝ) (n : ℕ) :
    (∫ σ, smear T w σ ^ (2*n+1) ∂ν.val.toMeasure) = 0 := by
  have hf : SpinLocal T (fun σ => smear T w σ ^ (2*n+1)) :=
    fun σ τ he => congrArg (· ^ (2*n+1)) (smear_local T w σ τ he)
  have h := hf.integral_reversal ν
  have hflip (σ : SpinConfiguration) (x : Site) : spinValue (fun i => !σ i) x = -spinValue σ x := by
    cases h : σ x <;> simp [spinValue, h]
  have he (σ : SpinConfiguration) : smear T w (fun i => !σ i) = -smear T w σ := by
    simp only [smear, hflip, mul_neg, Finset.sum_neg_distrib]
  have ho : Odd (2*n+1) := ⟨n, rfl⟩
  simp only [he, ho.neg_pow, integral_neg] at h
  linarith

/-- The finite labelled Wick inequality applies to arbitrary signed
coefficients dominated by the chosen envelope, even on a single face. -/
theorem wick_bound (hw : ∀ i ∈ T, |w i| ≤ W i) :
    HasWickMomentBound ν.val.toMeasure (smear T w)
      (∫ σ, smear T W σ ^ 2 ∂ν.val.toMeasure) := by
  intro n
  have hb := abs_integral_prod_spin_smear_le_wick ν n (fun i : ↥T => i.val)
    (fun _ i => w i.val) (fun _ i => W i.val) (fun _ i => hw i.val i.property)
  have hs (σ : ConstructiveQFT.Model.Ising3D.ScalingLimit.SpinConfiguration) (u : Site → ℝ) :
      (∑ i : ↥T, u i.val * ConstructiveQFT.Model.Ising3D.ScalingLimit.spinValue σ i.val) = smear T u σ :=
    Finset.sum_coe_sort T (fun i => u i * spinValue σ i)
  simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, ← sq, Nat.mul_comm n 2] at hb
  refine (le_abs_self _).trans (hb.trans_eq ?_)
  rw [div_eq_mul_inv]
  ring

theorem exp_smear (hw : ∀ i ∈ T, |w i| ≤ W i) (t : ℝ) :
    (∫ σ, Real.exp (t * smear T w σ) ∂ν.val.toMeasure) ≤
      Real.exp ((∫ σ, smear T W σ ^ 2 ∂ν.val.toMeasure) * t ^ 2 / 2) := by
  have ht (i : Site) (hi : i ∈ T) : |t * w i| ≤ |t| * W i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw i hi) (abs_nonneg _)
  have h := wick_bound ν ht
  have hc : Continuous (smear T (fun i => t * w i)) :=
    continuous_finsetSum _ fun i _ => (Sharp.continuous_spinValue i).const_mul _
  have hb := h.integral_exp_le hc.measurable
    (fun n => (hc.pow _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (smear_pow_odd ν T _)
  have he (u : Site → ℝ) (r : ℝ) (σ : SpinConfiguration) :
      smear T (fun i => r * u i) σ = r * smear T u σ := by
    simp only [smear, Finset.mul_sum, mul_assoc]
  simpa only [he, mul_pow, sq_abs, integral_mul_const, mul_comm (t ^ 2)] using hb

theorem subgaussian (X : State D → ℝ)
    (hr : ∀ σ, X (readPattern (stencil D) σ) = smear T w σ)
    (hw : ∀ i ∈ T, |w i| ≤ W i) (ha : 0 ≤ a)
    (hv : (∫ σ, smear T W σ ^ 2 ∂ν.val.toMeasure) ≤ a ^ 2) :
    Subgaussian (prior ν D) X a := by
  refine ⟨ha, fun t => ?_⟩
  rw [← integral_state ν D (fun ω => Real.exp (t * X ω))]
  simp only [hr]
  exact (exp_smear ν hw t).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) zero_le_two))

end StressTensor.Affine.Edge
end
