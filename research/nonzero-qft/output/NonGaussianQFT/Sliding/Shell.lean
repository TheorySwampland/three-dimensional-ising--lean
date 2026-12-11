module

public import NonzeroQFT.SelectionInfrared
import NonzeroQFT.AtlasUpperCube
import NonzeroQFT.BalancedSusceptibility

/-! Axis correlations and susceptibility ratios in the sliding infrared estimate. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- MMS bounds the rescaled axial correlation by the susceptibility per square radius. -/
private theorem axial_le_average {ν : CriticalState} (m : SelectionMMS ν) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * axialCorrelation ν n ≤ 27 * (boxSusceptibility ν n / (n : ℝ)^2) := by
  have hr : latticeRadius (Pi.single (0 : Fin 3) (n : ℤ)) = n := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : i = 0
      · simp [hi]
      · simp [Pi.single_eq_of_ne hi]
    · simpa [latticeRadius] using Finset.le_sup
        (f := fun i : Fin 3 => ((Pi.single 0 (n : ℤ) : Site) i).natAbs)
        (Finset.mem_univ (0 : Fin 3))
  have h := m.radial_bound ν.spinCorrelation_nonneg (Pi.single 0 (n : ℤ)) (hr.symm ▸ hn)
  rw [hr] at h
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

/-- The ordinary critical infrared estimate supplies a finite bound on the rescaled axis. -/
theorem axial_bounded {ν : CriticalState} (m : SelectionMMS ν) :
    ∃ A : ℝ, ∀ n : ℕ, 0 < n → (n : ℝ) * axialCorrelation ν n ≤ A := by
  obtain ⟨C, _, hC⟩ := exists_boxSusceptibility_quadratic_upper ν
  refine ⟨27 * C, fun n hn => (axial_le_average m hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (hC n hn)) (by norm_num)

/-- Once the rescaled axial correlation is bounded outside a cube, each new shell
has mass at most a constant times its radius. -/
private theorem shell_le {ν : CriticalState} (m : SelectionMMS ν) (r : ℕ) :
    (∑ x ∈ susceptibilityShell (r+1), spinCorrelation ν x) ≤
      26 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * axialCorrelation ν (r+1)) := by
  have hq : 0 ≤ axialCorrelation ν (r+1) := ν.spinCorrelation_nonneg _
  have h := Finset.sum_le_card_nsmul (susceptibilityShell (r+1)) (spinCorrelation ν)
    (axialCorrelation ν (r+1)) fun x hx =>
      (m.upper x).trans_eq (congrArg _ (mem_susceptibilityShell_succ_iff.mp hx))
  rw [nsmul_eq_mul, card_susceptibilityShell_succ] at h
  push_cast at h
  rw [← mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- Sum the rescaled axial estimate from the base radius outwards. The inner cube
is kept intact to avoid using this estimate below its range of validity. -/
theorem of_axial {ν : CriticalState} (m : SelectionMMS ν)
    (h : ∃ E : ℝ, 0 < E ∧ ∀ k : ℕ, 0 < k → ∀ n : ℕ, k ≤ n →
      (n : ℝ) * axialCorrelation ν n ≤ E * ((k : ℝ) * axialCorrelation ν k)) :
    SelectionSlidingInfrared ν := by
  obtain ⟨E, hE, haxis⟩ := h
  refine ⟨1 + 26 * E * 27, by positivity, ?_⟩
  intro r k hk hkr
  let B := boxSusceptibility ν k / (k : ℝ)^2
  have hχ : 0 ≤ boxSusceptibility ν k := Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hB : 0 ≤ B := by unfold B; positivity
  have hmass : boxSusceptibility ν r ≤ (1 + 26 * E * 27) * B * (r : ℝ)^2 := by
    induction r, hkr using Nat.le_induction with
    | base =>
      have he : B * (k : ℝ)^2 = boxSusceptibility ν k := div_mul_cancel₀ _ (by positivity)
      rw [mul_assoc, he]
      exact le_mul_of_one_le_left hχ (le_add_of_nonneg_right (by positivity))
    | succ n hn ih =>
      have hx : ((n : ℝ) + 1) * axialCorrelation ν (n+1) ≤ E * (27 * B) := by
        rw [← Nat.cast_succ]
        exact (haxis k hk (n+1) (hn.trans n.le_succ)).trans
          (mul_le_mul_of_nonneg_left (axial_le_average m hk) hE.le)
      have hs := (shell_le m n).trans (mul_le_mul_of_nonneg_left hx (by positivity))
      rw [boxSusceptibility_succ_eq_shell_add, Nat.cast_succ]
      refine (add_le_add hs ih).trans ?_
      linarith only [hB, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg hE.le hB)]
  have hr := hk.trans_le hkr
  exact (div_le_iff₀ (by positivity)).mpr hmass

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
