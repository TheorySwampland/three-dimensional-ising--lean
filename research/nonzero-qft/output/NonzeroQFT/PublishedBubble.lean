module

public import NonzeroQFT.SelectionSusceptibility
import NonzeroQFT.ContactKernel

/-! The passage from the critical axial lower bound to divergence of the bubble diagram. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped BigOperators Topology

/-- The denominator in the three-dimensional axial estimate (1.13) of
[Duminil-Copin–Panis](https://arxiv.org/html/2404.05700v2#S1.ThmThm3). -/
def criticalAxialDenominator (ν : CriticalState) (n : ℕ) : ℝ :=
  boxSusceptibility ν (4 * n) + (n : ℝ) *
    ∑ k ∈ Finset.range (4 * n + 1), ((k : ℝ) + 2) * axialCorrelation ν k

/-- The zero-field, three-dimensional critical specialization of the published
axial lower bound, needed only at arbitrarily large distances. The sharp length
in the paper is infinite at criticality, and the constant absorbs the factor
`criticalBeta⁻¹`. The identification of the paper's free
susceptibility threshold with `criticalBeta` uses the sharpness theorem and
its free-state long-range order remark in
[Aizenman–Barsky–Fernández](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf#page=3). -/
def PublishedCriticalAxialLowerBound (ν : CriticalState) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
    c ≤ axialCorrelation ν n * criticalAxialDenominator ν n

private def bubbleScale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

private theorem bubbleScale_pos {n : ℕ} (hn : 0 < n) : 0 < bubbleScale n := by
  unfold bubbleScale
  positivity

private theorem bubbleScale_sq (n : ℕ) : bubbleScale n ^ 2 = (n : ℝ) ^ 3 := by
  rw [bubbleScale, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem nat_le_bubbleScale {n : ℕ} (hn : 0 < n) : (n : ℝ) ≤ bubbleScale n := by
  have h : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  simpa [bubbleScale] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

private theorem sqrt_four_mul (n : ℕ) : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt n := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs]

private theorem bubbleScale_four (n : ℕ) : bubbleScale (4 * n) = 8 * bubbleScale n := by
  unfold bubbleScale
  rw [sqrt_four_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem sum_spin_le_sqrt_card (ν : CriticalState) (s : Finset Site) :
    (∑ x ∈ s, spinCorrelation ν x) ≤ Real.sqrt (s.card : ℝ) *
      Real.sqrt (∑ x ∈ s, spinCorrelation ν x ^ 2) := by
  simpa using Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => 1) (spinCorrelation ν)

private theorem sqrt_card_le_bubbleScale {s : Finset Site} {n : ℕ} (hn : 0 < n)
    (hs : s ⊆ box n) : Real.sqrt (s.card : ℝ) ≤ 6 * bubbleScale n := by
  have hcard : (s.card : ℝ) ≤ ((box n).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hs)
  have hbox := card_box_mul_le 1 n hn
  simp at hbox
  have h : (s.card : ℝ) ≤ (6 * bubbleScale n) ^ 2 := by
    rw [mul_pow, bubbleScale_sq]
    exact hcard.trans (hbox.trans (by gcongr; norm_num))
  exact Real.sqrt_le_iff.mpr ⟨by positivity [bubbleScale_pos hn], h⟩

private theorem boxSusceptibility_le_of_square_summable {ν : CriticalState}
    (h : Summable (fun x => spinCorrelation ν x ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → boxSusceptibility ν n ≤ C * bubbleScale n := by
  let B := ∑' x, spinCorrelation ν x ^ 2
  refine ⟨6 * (1 + Real.sqrt B), by positivity, fun n hn => ?_⟩
  have hsum : (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤ B :=
    h.sum_le_tsum _ (fun x _ => sq_nonneg (spinCorrelation ν x))
  calc
    _ ≤ Real.sqrt ((box n).card : ℝ) * Real.sqrt B :=
      (sum_spin_le_sqrt_card ν (box n)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _))
    _ ≤ 6 * bubbleScale n * Real.sqrt B :=
      mul_le_mul_of_nonneg_right (sqrt_card_le_bubbleScale hn (Finset.Subset.refl _))
        (Real.sqrt_nonneg _)
    _ ≤ _ := by nlinarith [bubbleScale_pos hn]

private theorem eventually_boxSusceptibility_lt_of_square_summable {ν : CriticalState}
    (h : Summable (fun x => spinCorrelation ν x ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, boxSusceptibility ν n < ε * bubbleScale n := by
  classical
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp h ((ε / 12) ^ 2) (by positivity)
  let M : ℝ := ∑ x ∈ s, spinCorrelation ν x
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * M / ε < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop 0, hlarge] with n hn hnlarge
  have hhead : M < ε / 2 * bubbleScale n := by
    have hnM := (div_lt_iff₀ hε).mp hnlarge
    nlinarith [mul_le_mul_of_nonneg_left (nat_le_bubbleScale hn) hε.le]
  have htail : (∑ x ∈ box n \ s, spinCorrelation ν x ^ 2) ≤ (ε / 12) ^ 2 :=
    (le_abs_self _).trans (hs _ Finset.sdiff_disjoint).le
  have hsqrt := Real.sqrt_le_sqrt htail
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  have hsum : (∑ x ∈ box n \ s, spinCorrelation ν x) ≤ ε / 2 * bubbleScale n := by
    calc
      _ ≤ Real.sqrt (((box n) \ s).card : ℝ) * (ε / 12) :=
        (sum_spin_le_sqrt_card ν _).trans
          (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))
      _ ≤ 6 * bubbleScale n * (ε / 12) :=
        mul_le_mul_of_nonneg_right (sqrt_card_le_bubbleScale hn Finset.sdiff_subset)
          (by positivity)
      _ = _ := by ring
  have hinter : (∑ x ∈ box n ∩ s, spinCorrelation ν x) ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun x _ _ => ν.spinCorrelation_nonneg x)
  rw [boxSusceptibility, ← Finset.sum_inter_add_sum_sdiff (box n) s (spinCorrelation ν)]
  linarith

private theorem axial_mul_bubbleScale_le {ν : CriticalState} {K : ℝ}
    (havg : ∀ x : Site, 0 < latticeRadius x →
      spinCorrelation ν x ≤ K * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3)
    {n : ℕ} (hn : 0 < n) :
    axialCorrelation ν n * bubbleScale n ≤ K * (boxSusceptibility ν n / bubbleScale n) := by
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
  have hb : 0 < bubbleScale n := bubbleScale_pos hn
  have hs := havg (Pi.single (0 : Fin 3) (n : ℤ)) (by simpa [hr])
  rw [hr, ← bubbleScale_sq] at hs
  rw [← mul_div_assoc, le_div_iff₀ hb, mul_assoc, ← pow_two]
  exact (le_div_iff₀ (pow_pos hb 2)).mp hs

private theorem sum_inv_sqrt_succ_le (m : ℕ) :
    (∑ k ∈ Finset.range m, (Real.sqrt ((k : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hroot : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
    have hmono : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by gcongr; linarith
    have hdiff : (Real.sqrt ((m : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
      rw [inv_eq_one_div, div_le_iff₀ hroot]
      calc
        1 = (Real.sqrt ((m : ℝ) + 1)) ^ 2 - (Real.sqrt m) ^ 2 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 1), Real.sq_sqrt (by positivity)]
          ring
        _ = (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) *
            (Real.sqrt ((m : ℝ) + 1) + Real.sqrt m) := by ring
        _ ≤ (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) *
            (2 * Real.sqrt ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmono)
        _ = _ := by ring
    linarith

private theorem criticalAxialDenominator_le_of_square_summable {ν : CriticalState}
    {K : ℝ} (hK : 0 < K)
    (havg : ∀ x : Site, 0 < latticeRadius x →
      spinCorrelation ν x ≤ K * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3)
    (h : Summable (fun x => spinCorrelation ν x ^ 2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → criticalAxialDenominator ν n ≤ D * bubbleScale n := by
  obtain ⟨C, hC, hχ⟩ := boxSusceptibility_le_of_square_summable h
  let A := K * C
  have hA : 0 < A := mul_pos hK hC
  have hG {k : ℕ} (hk : 0 < k) : axialCorrelation ν k * bubbleScale k ≤ A :=
    (axial_mul_bubbleScale_le havg hk).trans <| mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (bubbleScale_pos hk)).mpr (hχ k hk)) hK.le
  have hweight (k : ℕ) : ((k.succ : ℝ) + 2) * axialCorrelation ν k.succ ≤
      3 * A * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
    have hG0 : 0 ≤ axialCorrelation ν k.succ := ν.spinCorrelation_nonneg _
    have hG1 := hG (Nat.succ_pos k)
    simp only [bubbleScale, Nat.cast_succ] at hG1
    rw [Nat.cast_succ, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hk hG0) hpos.le]
  have hsum (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 2) * axialCorrelation ν k) ≤
        2 + 6 * A * Real.sqrt m := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, axialCorrelation, Pi.single_zero, spinCorrelation_zero, mul_one]
    have hh := Finset.sum_le_sum (s := Finset.range m) (fun k _ => hweight k)
    rw [← Finset.mul_sum] at hh
    have hh' := mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le m) (by positivity : 0 ≤ 3 * A)
    change (∑ k ∈ Finset.range m, ((k.succ : ℝ) + 2) * axialCorrelation ν k.succ) + 2 ≤ _
    linarith
  refine ⟨8 * C + 2 + 12 * A, by positivity, fun n hn => ?_⟩
  have hχ₄ := hχ (4 * n) (by omega)
  rw [bubbleScale_four] at hχ₄
  have hsum₄ := hsum (4 * n)
  rw [sqrt_four_mul] at hsum₄
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ C * (8 * bubbleScale n) + (n : ℝ) * (2 + 6 * A * (2 * Real.sqrt n)) :=
      add_le_add hχ₄ (mul_le_mul_of_nonneg_left hsum₄ hn0)
    _ = (8 * C + 12 * A) * bubbleScale n + 2 * (n : ℝ) := by
      unfold bubbleScale
      ring
    _ ≤ _ := by linarith [nat_le_bubbleScale hn]

/-- The axial estimate suffices for critical bubble divergence. A finite bubble
would bound the axial denominator by a multiple of `n * √n`, while the same
normalization of the axial correlation tends to zero by the native box average. -/
theorem CriticalState.not_summable_spinCorrelation_sq_of_axial_lower_bound (ν : CriticalState)
    (hlower : PublishedCriticalAxialLowerBound ν) :
    ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2) := by
  intro hbubble
  obtain ⟨c, hc, hlower⟩ := hlower
  obtain ⟨K, hK, havg⟩ := ν.boxAverageBound
  obtain ⟨D, hD, hden⟩ := criticalAxialDenominator_le_of_square_summable hK havg hbubble
  have hε : 0 < c / (K * D) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_boxSusceptibility_lt_of_square_summable hbubble hε)
  obtain ⟨n, hn, hlower_n⟩ := hlower (max N 1)
  have hnpos : 0 < n := by omega
  have hG : 0 ≤ axialCorrelation ν n := ν.spinCorrelation_nonneg _
  have hχ := (div_lt_iff₀ (bubbleScale_pos hnpos)).mpr (hN n (by omega))
  have hsmall := (axial_mul_bubbleScale_le havg hnpos).trans_lt
    (mul_lt_mul_of_pos_left hχ hK)
  have hprod := mul_lt_mul_of_pos_right hsmall hD
  have hcancel : K * (c / (K * D)) * D = c := by field_simp
  rw [hcancel] at hprod
  have hupper := mul_le_mul_of_nonneg_left (hden n hnpos) hG
  nlinarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
