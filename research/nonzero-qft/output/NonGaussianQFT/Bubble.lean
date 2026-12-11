module

public import NonzeroQFT.BalancedSusceptibility
public import NonzeroQFT.SelectionSusceptibility

/-! The squared two-point function summed up to a susceptibility record. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- On a box outside a smaller concentric cube, estimate one factor by the box
average and sum the remaining factor by susceptibility. -/
private theorem bubble_outer_box (ν : CriticalState) {K : ℝ} (hK : 0 < K)
    (havg : ∀ x : Site, 0 < latticeRadius x →
      spinCorrelation ν x ≤ K * boxSusceptibility ν (latticeRadius x) /
        (latticeRadius x : ℝ)^3)
    (n m : ℕ) {d : ℝ} (hd : 0 < d) (hsep : d ≤ (m : ℝ) + 1) :
    (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤
      K * boxSusceptibility ν n ^ 2 / d ^ 3 + ∑ x ∈ box m, spinCorrelation ν x ^ 2 := by
  have hχ : 0 ≤ boxSusceptibility ν n :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hpoint (x : Site) (hx : x ∈ box n \ box m) :
      spinCorrelation ν x ≤ K * boxSusceptibility ν n / d ^ 3 := by
    obtain ⟨hxn, hxm⟩ := Finset.mem_sdiff.mp hx
    have hr := mem_box_iff_latticeRadius_le.mp hxn
    have hm : m < latticeRadius x := lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr hxm)
    have hd' : d ≤ (latticeRadius x : ℝ) :=
      hsep.trans (by exact_mod_cast Nat.succ_le_of_lt hm)
    have hmono : boxSusceptibility ν (latticeRadius x) ≤ boxSusceptibility ν n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => ν.spinCorrelation_nonneg y)
      intro y hy
      exact mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans hr)
    calc
      _ ≤ K * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3 :=
        havg x ((Nat.zero_le m).trans_lt hm)
      _ ≤ K * boxSusceptibility ν n / (latticeRadius x : ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hK.le) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hK.le hχ) (by positivity)
        (pow_le_pow_left₀ hd.le hd' _)
  have hout : (∑ x ∈ box n \ box m, spinCorrelation ν x ^ 2) ≤
      K * boxSusceptibility ν n ^ 2 / d ^ 3 := by
    calc
      _ ≤ K * boxSusceptibility ν n / d ^ 3 *
          ∑ x ∈ box n \ box m, spinCorrelation ν x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x hx => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hpoint x hx) (ν.spinCorrelation_nonneg x)
      _ ≤ K * boxSusceptibility ν n / d ^ 3 * boxSusceptibility ν n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun x _ _ => ν.spinCorrelation_nonneg x)
      _ = _ := by ring
  have hsub : box n ⊆ (box n \ box m) ∪ box m := by
    rw [Finset.sdiff_union_self_eq_union]
    exact Finset.subset_union_left
  calc
    _ ≤ ∑ x ∈ (box n \ box m) ∪ box m, spinCorrelation ν x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sq_nonneg _
    _ ≤ _ := by
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2)]
      exact add_le_add_left hout _

/-- A power envelope on all smaller susceptibilities gives a summable geometric
series over successive half boxes. The constant is independent of the envelope
height and the final radius. -/
private theorem exists_bubble_bound_of_envelope (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 ≤ A → ∀ N : ℕ, 0 < N →
      (∀ r : ℕ, 0 < r → r ≤ N →
        boxSusceptibility ν r ^ 2 / (r : ℝ) ^ (3 + δ : ℝ) ≤ A) →
      (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤ C * A * (N : ℝ) ^ δ := by
  obtain ⟨K, hK, havg⟩ := ν.boxAverageBound
  let q := (1 / 2 : ℝ) ^ δ
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  let C := (8 * K + 1) / (1 - q)
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hq')
  have heq : C * (1 - q) = 8 * K + 1 := div_mul_cancel₀ _ (sub_pos.mpr hq').ne'
  have hC1 : 1 ≤ C := by linarith [mul_pos hC hq]
  have hstep : 8 * K + C * q ≤ C := by linarith
  refine ⟨C, hC, ?_⟩
  intro A hA N
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hrec
    by_cases hn1 : n = 1
    · subst n
      have h1 : boxSusceptibility ν 1 ^ 2 ≤ A := by simpa using hrec 1 Nat.one_pos le_rfl
      calc
        _ ≤ boxSusceptibility ν 1 ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ => ν.spinCorrelation_nonneg x)
        _ ≤ A := h1
        _ ≤ C * A * ((1 : ℕ) : ℝ) ^ δ := by
          simpa using mul_le_mul_of_nonneg_right hC1 hA
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsep : (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show n ≤ (n / 2 + 1) * 2 by omega)
    have houter : K * boxSusceptibility ν n ^ 2 / ((n : ℝ) / 2) ^ 3 ≤
        8 * K * A * (n : ℝ) ^ δ := by
      have hb := hrec n hn le_rfl
      rw [Real.rpow_add hn', Real.rpow_ofNat] at hb
      have hpow := Real.rpow_pos_of_pos hn' δ
      calc
        _ = 8 * K * (boxSusceptibility ν n ^ 2 / ((n : ℝ)^3 * (n : ℝ)^δ)) *
            (n : ℝ)^δ := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have hinner : (∑ x ∈ box (n / 2), spinCorrelation ν x ^ 2) ≤
        C * q * A * (n : ℝ) ^ δ := by
      have hh : ((n / 2 : ℕ) : ℝ) ≤ 1 / 2 * (n : ℝ) := by
        simpa only [Nat.cast_ofNat, one_div, div_eq_inv_mul, mul_one] using
          (Nat.cast_div_le (α := ℝ) (m := n) (n := 2))
      calc
        _ ≤ C * A * ((n / 2 : ℕ) : ℝ) ^ δ :=
          ih (n / 2) (by omega) (by omega) (fun r hr hl => hrec r hr (by omega))
        _ ≤ C * A * (1 / 2 * (n : ℝ)) ^ δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hδ.le) (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) hn'.le]; unfold q; ring
    calc
      _ ≤ _ := bubble_outer_box ν hK havg n (n / 2) (by positivity) hsep
      _ ≤ _ := add_le_add houter hinner
      _ = (8 * K + C * q) * A * (n : ℝ) ^ δ := by ring
      _ ≤ _ := by gcongr

/-- At a historical maximum of the susceptibility squared divided by the
radius to power `3 + δ`, the bubble is controlled by its macroscopic scale. -/
theorem CriticalState.exists_bubble_bound_of_record (ν : CriticalState)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∀ r : ℕ, 0 < r → r ≤ N →
        boxSusceptibility ν r ^ 2 / (r : ℝ) ^ (3 + δ : ℝ) ≤
          boxSusceptibility ν N ^ 2 / (N : ℝ) ^ (3 + δ : ℝ)) →
      (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤ C * boxSusceptibility ν N ^ 2 / (N : ℝ)^3 := by
  obtain ⟨C, hC, hb⟩ := exists_bubble_bound_of_envelope ν hδ
  refine ⟨C, hC, ?_⟩
  intro N hN hrec
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (hb _ (by positivity) N (by omega) hrec).trans_eq ?_
  rw [Real.rpow_add hn, Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos hn δ
  field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
