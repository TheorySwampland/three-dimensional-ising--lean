module

public import NonzeroQFT.ContactKernel
public import NonzeroQFT.OSCorrelationPositivity
public import NonzeroQFT.WickPairing
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Pointwise Wick domination for the probe-normalized cutoff correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The probe-normalized two-point weight is symmetric in its two sites. -/
theorem contactKernel_comm (ν : CriticalState) (N : ℕ) (x y : Site) :
    contactKernel ν N x y = contactKernel ν N y x := by
  simp only [contactKernel, ← ν.correlate x y, ← ν.correlate y x, mul_comm (spinValue _ x)]

/-- The Wick bound dominates an even cutoff correlation by the corresponding
products of probe-normalized two-point weights. -/
theorem HasSpinWickBound.norm_cutoff_le_contactKernel {ν : CriticalState}
    (h : HasSpinWickBound ν.val) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (z : Fin k × Fin 2 → Site) :
    ‖cutoffSpinCorrelation ν.val selectionProbe (N : ℝ)⁻¹
      (z ∘ (finProdFinEquiv : Fin k × Fin 2 ≃ Fin (k * 2)).symm)‖ ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, contactKernel ν N (z (π (l, 0))) (z (π (l, 1))) := by
  let e : Fin k × Fin 2 ≃ Fin (k * 2) := finProdFinEquiv
  let a := (N : ℝ)⁻¹
  let c := (normalization ν selectionProbe a)⁻¹ * a ^ 3
  let B := ((2 : ℝ) ^ k * k.factorial)⁻¹
  let P (π : Equiv.Perm (Fin k × Fin 2)) (l : Fin k) :=
    ∫ σ, spinValue σ (z (π (l, 0))) * spinValue σ (z (π (l, 1))) ∂ν.val.toMeasure
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN)
  change ‖cutoffSpinCorrelation ν.val selectionProbe a (z ∘ e.symm)‖ ≤ _
  rw [Real.norm_of_nonneg (ν.cutoffSpinCorrelation_nonneg selectionProbe ha (z ∘ e.symm))]
  have hprod (σ : SpinConfiguration) :
      (∏ i, spinValue σ ((z ∘ e.symm) i)) = ∏ i, spinValue σ (z i) :=
    e.symm.prod_comp (fun i => spinValue σ (z i))
  rw [cutoffSpinCorrelation, integral_congr_ae (.of_forall hprod)]
  change c ^ (k * 2) * (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) ≤ _
  have hc : c ^ (k * 2) = (c ^ 2) ^ k := by rw [Nat.mul_comm k 2, pow_mul]
  have hscale : 0 ≤ c ^ (k * 2) := by rw [hc]; exact pow_nonneg (sq_nonneg c) k
  have hkernel (π : Equiv.Perm (Fin k × Fin 2)) (l : Fin k) :
      contactKernel ν N (z (π (l, 0))) (z (π (l, 1))) = c ^ 2 * P π l :=
    congrArg (fun t : ℝ => c ^ 2 * t) (ν.correlate _ _).symm
  have hpair (π : Equiv.Perm (Fin k × Fin 2)) :
      c ^ (k * 2) * (∏ l, P π l) =
        ∏ l : Fin k, contactKernel ν N (z (π (l, 0))) (z (π (l, 1))) := by
    simp only [hkernel, Finset.prod_mul_distrib, Fin.prod_const, hc]
  calc
    _ ≤ c ^ (k * 2) * (B * ∑ π, ∏ l, P π l) := mul_le_mul_of_nonneg_left (h k z) hscale
    _ = B * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, contactKernel ν N (z (π (l, 0))) (z (π (l, 1))) := by
      rw [mul_left_comm, Finset.mul_sum, Finset.sum_congr rfl (fun π _ => hpair π)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
