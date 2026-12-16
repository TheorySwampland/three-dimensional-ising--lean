module

public import UniqueCFT.Lattice.Transfer.Screen
public import UniqueCFT.Lattice.Transfer.Family
public import UniqueCFT.Lattice.Transfer.Gaussian
import Mathlib.Tactic.Ring

/-!
# The signed likelihood of a first-endpoint test

The report may be oriented either way across the separator.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Entropy Mixing QFTModel.Ising3D
open Observation Gaussian

variable {ν : CriticalState} {I H K : Finset Site} {ε : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : SpinConfiguration → E} {F G : SpinConfiguration → ℝ}

omit [BorelSpace E] in
theorem ReportGap.symm (h : ReportGap ν K I H S ε) : ReportGap ν K H I S ε := by
  intro u v lu lv hu hv
  have ht := h v u lv lu hv hu
  simpa only [Sharp.posteriorProduct, mul_right_comm (atom ν K _),
    mul_comm (Mixture.density (atom ν K * record v) (record S) _)] using ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_record (ν : CriticalState) (K : Finset Site) (lh : Reads K S)
    (lf : SpinLocal K F) (y : E) :
    Mixture.density (atom ν K * record F) (record S) y =
      ∫ τ, F τ * kernel (S τ) y ∂ν.val.toMeasure := by
  have hr : Reads K F := lf
  have he (τ : SpinConfiguration) :
      F τ * kernel (S τ) y = record F (readPattern K τ) * kernel (record S (readPattern K τ)) y :=
    by rw [hr.record_eq, lh.record_eq]
  simp_rw [he]
  rw [integral_record ν K (fun x => record F x * kernel (record S x) y)]
  simp only [Mixture.density, Pi.mul_apply, mul_assoc]

theorem ReportGap.pairing (h : ReportGap ν K I H S ε) (hi : I ⊆ K) (hh : H ⊆ K)
    (hs : Reads K S) (lf : SpinLocal I F) (lg : SpinLocal H G)
    (hf : ∀ τ, |F τ| ≤ 1) (hg : ∀ τ, |G τ| ≤ 1) :
    |∫ τ, F τ * G τ ∂ν.val.toMeasure| ≤ ε +
      ∫ y, |∫ τ, F τ * kernel (S τ) y ∂ν.val.toMeasure| ∂stdGaussian E := by
  have hF : Reads K F := lf.mono hi
  have hG : Reads K G := lg.mono hh
  have hf' : ∀ x : Pattern K, |record F x| ≤ 1 := fun _ => hf _
  have hg' : ∀ x : Pattern K, |record G x| ≤ 1 := fun _ => hg _
  have he : (∫ τ, F τ * G τ ∂ν.val.toMeasure) =
      ∑ x, atom ν K x * record F x * record G x := by
    have eq (τ : SpinConfiguration) :
        F τ * G τ = record F (readPattern K τ) * record G (readPattern K τ) :=
      by rw [hF.record_eq, hG.record_eq]
    simp_rw [eq]
    rw [integral_record ν K (fun x => record F x * record G x)]
    simp only [mul_assoc]
  rw [he]
  simp_rw [← weighted_record ν K hs (lf.mono hi)]
  let R := Sharp.posteriorProduct (atom ν K) (record S) (record F) (record G)
  have hp : ∀ x, 0 ≤ atom ν K x := fun _ => measureReal_nonneg
  have h1 : ∑ x, atom ν K x = 1 := Entropy.Transfer.sum_pattern ν.val K
  have htri := abs_sub_le (∑ x, atom ν K x * record F x * record G x) (∫ y, R y ∂stdGaussian E) 0
  rw [sub_zero, sub_zero] at htri
  refine htri.trans ?_
  refine add_le_add (h _ _ lf lg hf hg) (abs_integral_le_integral_abs.trans
    (integral_mono (Sharp.integrable_posteriorProduct hp h1 hf' hg' (record S)).abs
      (Mixture.integrable_density _ _).abs ?_))
  intro y
  change |R y| ≤ _
  unfold R
  rw [Sharp.posteriorProduct_eq hp h1, weighted_mean hp h1, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Mixture.abs_mean_le _ _ _ hp h1 hg' y)

end UniqueCFT.Transfer
end
