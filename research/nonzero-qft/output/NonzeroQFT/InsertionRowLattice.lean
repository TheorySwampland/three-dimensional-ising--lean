module

public import NonzeroQFT.ContactKernel
public import NonzeroQFT.SelectionInfrared
public import NonzeroQFT.SelectionSusceptibility
public import NonzeroQFT.SelectionTranslateSupport

/-! A global off-diagonal bound on the two-site kernel in probe units. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- The normalized two-site kernel, divided by the two cell volumes, is bounded by
the sum of the inverse cube and the inverse of the physical separation at each
radius with the same far-distance bound. -/
private theorem CriticalState.exists_contactKernel_global_bound_of_farPointwiseBound
    (ν : CriticalState) {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N → SelectionFarPointwiseBound ν D N → ∀ x y : Site,
      let d := dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y)
      0 < d → contactKernel ν N x y ≤ A * (d⁻¹ ^ 3 + d⁻¹) * ((N : ℝ)⁻¹)^6 := by
  obtain ⟨K, hK, havg⟩ := ν.boxAverageBound
  obtain ⟨B, hB, hvar⟩ := ν.exists_susceptibility_le_normalization_sq 1
  let A := max (K * B) D
  have hDA : D ≤ A := le_max_right _ _
  have hKBA : K * B ≤ A := le_max_left _ _
  have hA := hD.trans_le hDA
  refine ⟨A, hA, ?_⟩
  intro N hn_nat hfar x y d hd
  let n : ℝ := N
  let a := n⁻¹
  let z := y - x
  let r := latticeRadius z
  let c := ((normalization ν selectionProbe a)⁻¹ * a^3)^2
  have hn : 0 < n := Nat.cast_pos.mpr hn_nat
  have hdist : (r : ℝ) / n = d := by
    rw [latticeRadius_div_eq_norm_sub, ← dist_eq_norm, dist_comm]
  change c * spinCorrelation ν z ≤ A * (d⁻¹ ^ 3 + d⁻¹) * a^6
  by_cases hlarge : N ≤ r
  · calc
      _ ≤ D * a^6 / d := by simpa only [← hdist] using hfar z hlarge
      _ = D * d⁻¹ * a^6 := by rw [div_eq_mul_inv]; ring
      _ ≤ A * (d⁻¹ ^ 3 + d⁻¹) * a^6 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hDA (le_add_of_nonneg_left (by positivity)) (by positivity) hA.le)
          (by positivity)
  · have hr_real : 0 < (r : ℝ) :=
      (div_pos_iff_of_pos_right hn).mp (hdist ▸ hd : 0 < (r : ℝ) / n)
    have hr : 0 < r := Nat.cast_pos.mp hr_real
    have hrN : (r : ℤ) ≤ N := Nat.cast_le.mpr (le_of_not_ge hlarge)
    have hχ : boxSusceptibility ν r ≤ boxSusceptibility ν N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => ν.spinCorrelation_nonneg u)
      intro u hu
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
      exact Finset.mem_Icc.mpr ⟨(neg_le_neg hrN).trans hl, hh.trans hrN⟩
    have hmass : c * boxSusceptibility ν N ≤ B / n^3 :=
      contactKernel_susceptibility_bound hn_nat (by simpa only [one_mul] using hvar N hn_nat)
    calc
      _ ≤ c * (K * boxSusceptibility ν r / (r : ℝ)^3) :=
        mul_le_mul_of_nonneg_left (havg z hr) (sq_nonneg _)
      _ ≤ c * (K * boxSusceptibility ν N / (r : ℝ)^3) := by gcongr
      _ = (K / (r : ℝ)^3) * (c * boxSusceptibility ν N) := by ring
      _ ≤ (K / (r : ℝ)^3) * (B / n^3) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (K * B) * d⁻¹ ^ 3 * a^6 := by
        rw [← hdist]
        dsimp only [a]
        field_simp [hn.ne', hr_real.ne']
      _ ≤ A * (d⁻¹ ^ 3 + d⁻¹) * a^6 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hKBA (le_add_of_nonneg_right (by positivity)) (by positivity) hA.le)
          (by positivity)

/-- The normalized two-site kernel, divided by the two cell volumes, is bounded by
the sum of the inverse cube and the inverse of the physical separation. -/
theorem CriticalState.exists_contactKernel_global_bound (ν : CriticalState)
    (hIR : SelectionSlidingInfrared ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 32 ≤ N → ∀ x y : Site,
      let d := dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y)
      0 < d → contactKernel ν N x y ≤ A * (d⁻¹ ^ 3 + d⁻¹) * ((N : ℝ)⁻¹)^6 := by
  obtain ⟨D, hD, hfar⟩ := selectionProbe_pointwise_decay_of_boxAverage ν.boxAverageBound hIR
  obtain ⟨A, hA, hbound⟩ := ν.exists_contactKernel_global_bound_of_farPointwiseBound hD
  refine ⟨A, hA, fun N hN => hbound N (by omega) ?_⟩
  exact hfar N hN

/-- The two-site kernel has the same envelope eventually along a sequence with
uniform normalized decay beyond physical distance one. -/
theorem CriticalState.exists_contactKernel_global_bound_of_pointwiseDecay (ν : CriticalState)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hIR : SelectedPointwiseDecay ν N) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ x y : Site,
      let d := dist (latticePoint (N j : ℝ)⁻¹ x) (latticePoint (N j : ℝ)⁻¹ y)
      0 < d → contactKernel ν (N j) x y ≤ A * (d⁻¹ ^ 3 + d⁻¹) * ((N j : ℝ)⁻¹)^6 := by
  obtain ⟨D, hD, hfar⟩ := hIR
  obtain ⟨A, hA, hbound⟩ := ν.exists_contactKernel_global_bound_of_farPointwiseBound hD
  refine ⟨A, hA, ?_⟩
  filter_upwards [hN.eventually_ge_atTop 1, hfar] with j hj hfarj
  exact hbound (N j) hj hfarj

end ConstructiveQFT.Model.Ising3D.ScalingLimit
