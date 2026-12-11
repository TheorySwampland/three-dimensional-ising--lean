module

public import NonzeroQFT.AtlasUpperCubeGeometry
public import NonzeroQFT.SelectionInfrared
public import NonGaussianQFT.Fourier.Basic
public import NonzeroQFT.SelectionSusceptibility

/-! A separated, signed eight-cube test of the damped critical covariance. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

private theorem box_damping_lower {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hclose : 1 / 2 ≤ ρ ^ r) {x : Site} (hx : x ∈ box r) :
    (1 / 8 : ℝ) ≤ ρ ^ (∑ i, (x i).natAbs) := by
  have hx' : (∑ i, (x i).natAbs) ≤ r * 3 := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    calc
      _ ≤ ∑ _i : Fin 3, r := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hx i
        omega
      _ = r * 3 := by simp [Nat.mul_comm]
  calc
    _ = (1 / 2 : ℝ)^3 := by norm_num
    _ ≤ (ρ^r)^3 := pow_le_pow_left₀ (by norm_num) hclose 3
    _ = ρ^(r*3) := (pow_mul ρ r 3).symm
    _ ≤ _ := pow_le_pow_of_le_one hρ.le hρ' hx'

private theorem box_far_bound {ν : CriticalState} {B : ℝ} (hB : 0 < B)
    (m : ∀ x : Site, 0 < latticeRadius x →
      spinCorrelation ν x ≤ B * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3)
    {K : ℝ} (hK : 0 < K)
    (sliding : ∀ t k : ℕ, 0 < k → k ≤ t →
      boxSusceptibility ν t / (t : ℝ)^2 ≤ K * (boxSusceptibility ν k / (k : ℝ)^2))
    {r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    {x : Site} (hx : M * r ≤ latticeRadius x) :
    spinCorrelation ν x ≤ B * K * boxSusceptibility ν r / (M * (r : ℝ)^3) := by
  have hxr : r ≤ latticeRadius x := (Nat.le_mul_of_pos_left r hM).trans hx
  have hxpos := hr.trans_le hxr
  have hrc : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hMc : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hxc : 0 < (latticeRadius x : ℝ) := Nat.cast_pos.mpr hxpos
  have hχ : 0 ≤ boxSusceptibility ν r :=
    Finset.sum_nonneg fun y _ => ν.spinCorrelation_nonneg y
  calc
    _ ≤ _ := m x hxpos
    _ = B * (boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^2) /
        (latticeRadius x : ℝ) := by field_simp
    _ ≤ B * (K * (boxSusceptibility ν r / (r : ℝ)^2)) / (M * (r : ℝ)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast hx)
      exact mul_le_mul_of_nonneg_left (sliding _ _ hr hxr) hB.le
    _ = _ := by field_simp

private theorem damped_nonneg_box (ν : CriticalState) {ρ : ℝ} (hρ : 0 < ρ) (x : Site) :
    0 ≤ damped ν ρ x :=
  mul_nonneg (pow_nonneg hρ.le _) (ν.spinCorrelation_nonneg x)

/-- Each cube alone sees the entire susceptibility of the cube of half its radius. -/
private theorem box_diagonal (ν : CriticalState) {r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hclose : 1 / 2 ≤ ρ ^ r) :
    (r : ℝ)^3 * boxSusceptibility ν r ≤
      ∑ x ∈ box (2*r), ∑ y ∈ box (2*r), damped ν ρ (y - x) := by
  have hχ : 0 ≤ boxSusceptibility ν r :=
    Finset.sum_nonneg fun y _ => ν.spinCorrelation_nonneg y
  have ha : 8 * (r : ℝ)^3 ≤ ((box r).card : ℝ) := by
    rw [box_card_cast, show (8 : ℝ) = 2^3 by norm_num, ← mul_pow]
    gcongr
    linarith
  have hb : (1 / 8 : ℝ) * boxSusceptibility ν r ≤ ∑ x ∈ box r, damped ν ρ x := by
    rw [boxSusceptibility, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (box_damping_lower hρ hρ' hclose hx)
      (ν.spinCorrelation_nonneg x)
  calc
    _ = (8 * (r : ℝ)^3) * ((1 / 8) * boxSusceptibility ν r) := by ring
    _ ≤ ((box r).card : ℝ) * ∑ x ∈ box r, damped ν ρ x :=
      mul_le_mul ha hb (by positivity) (by positivity)
    _ ≤ _ := box_card_mul_sum_le_sum_pair_displacement r _ (damped_nonneg_box ν hρ)

private theorem cornerSign_sq (ε : Fin 3 → Bool) : cornerSign ε * cornerSign ε = 1 := by
  rw [cornerSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> norm_num

private theorem box_displacement {r M : ℕ} {ε δ : Fin 3 → Bool} (hne : ε ≠ δ)
    {x y : Site} (hx : x ∈ box (2*r)) (hy : y ∈ box (2*r)) :
    M*r ≤ latticeRadius (y - x + (offset ((M+4)*r) δ - offset ((M+4)*r) ε)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply le_trans _ (Finset.le_sup
    (f := fun j => ((y - x + (offset ((M+4)*r) δ - offset ((M+4)*r) ε)) j).natAbs)
    (Finset.mem_univ i))
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy
  have hxi := hx i
  have hyi := hy i
  simp only [Pi.add_apply, Pi.sub_apply, offset, Nat.add_mul]
  cases hε : ε i <;> cases hδ : δ i <;> simp [hε, hδ] at hi ⊢ <;> omega

private theorem box_cross_small {r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    {B K χ : ℝ} (hB : 0 < B) (hK : 0 < K) (hχ : 0 ≤ χ)
    (hlarge : 16 * 125^2 * B * K ≤ (M : ℝ)) :
    ((box (2*r)).card : ℝ) * (((box (2*r)).card : ℝ) *
      (B * K * χ / (M * (r : ℝ)^3))) ≤ (r : ℝ)^3 * χ / 16 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrc : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hMc : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsize : ((box (2*r)).card : ℝ) ≤ 125 * (r : ℝ)^3 := by
    rw [box_card_cast, show (125 : ℝ) = 5^3 by norm_num, ← mul_pow]
    push_cast
    gcongr
    linarith
  calc
    _ ≤ (125 * (r : ℝ)^3) * (125 * (r : ℝ)^3 * (B * K * χ / (M * (r : ℝ)^3))) := by
      gcongr
    _ = (r : ℝ)^3 * χ / 16 * ((16 * 125^2 * B * K) / M) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hMc).mpr hlarge)

/-- The eight diagonal contributions dominate the sum of all cross terms. -/
private theorem signed_corner_lower (q : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hdiag : ∀ ε, a ≤ q ε ε)
    (hcross : ∀ ε δ, ε ≠ δ → 0 ≤ q ε δ ∧ q ε δ ≤ a / 16) :
    4 * a ≤ ∑ ε, ∑ δ, cornerSign ε * cornerSign δ * q ε δ := by
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by simp
  calc
    _ = ∑ ε : Fin 3 → Bool, ∑ δ : Fin 3 → Bool, ((if ε = δ then a else 0) - a / 16) := by
      simp only [Finset.sum_sub_distrib, Fintype.sum_ite_eq, Finset.sum_const,
        Finset.card_univ, hcard, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun δ _ => ?_
      by_cases h : ε = δ
      · subst δ
        rw [ite_eq_left rfl, cornerSign_sq, one_mul]
        exact (sub_le_self _ (div_nonneg ha (by norm_num))).trans (hdiag ε)
      · rw [ite_eq_right h, zero_sub]
        obtain ⟨hn, hs⟩ := hcross ε δ h
        have hsq : (cornerSign ε * cornerSign δ)^2 = 1 := by
          rw [mul_pow, sq, sq, cornerSign_sq, cornerSign_sq, one_mul]
        have hl : -1 ≤ cornerSign ε * cornerSign δ := by
          nlinarith [sq_nonneg (cornerSign ε * cornerSign δ + 1)]
        exact (neg_le_neg hs).trans (by
          simpa using mul_le_mul_of_nonneg_right hl hn)

/-- A separation depending only on the state suffices for the signed sum of the
eight translated cubes to control the susceptibility on every damping scale. -/
theorem exists_corner_bound (ν : CriticalState) (hIR : SelectionSlidingInfrared ν) :
    ∃ A : ℕ, 0 < A ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (1/2 : ℝ) ≤ ρ^r → c * (r : ℝ)^3 * boxSusceptibility ν r ≤
        ∑ ε : Fin 3 → Bool, ∑ δ : Fin 3 → Bool, cornerSign ε * cornerSign δ *
          ∑ x ∈ box (2*r), ∑ y ∈ box (2*r),
            damped ν ρ (y - x + (offset (A*r) δ - offset (A*r) ε)) := by
  obtain ⟨B, hB, hrad⟩ := ν.boxAverageBound
  obtain ⟨K, hK, hs⟩ := hIR
  obtain ⟨M, hlarge⟩ := exists_nat_gt (16 * 125^2 * B * K)
  have hM : 0 < M := Nat.cast_pos (α := ℝ) |>.mp
    ((by positivity : 0 < 16 * 125^2 * B * K).trans hlarge)
  refine ⟨M+4, by omega, 4, by norm_num, ?_⟩
  intro r hr ρ hρ hρ' hclose
  have hχ : 0 ≤ boxSusceptibility ν r :=
    Finset.sum_nonneg fun y _ => ν.spinCorrelation_nonneg y
  rw [mul_assoc]
  refine signed_corner_lower
    (fun ε δ => ∑ x ∈ box (2*r), ∑ y ∈ box (2*r),
      damped ν ρ (y - x + (offset ((M+4)*r) δ - offset ((M+4)*r) ε)))
    (by positivity) ?_ ?_
  · intro ε
    simpa using box_diagonal ν hρ hρ'.le hclose
  · intro ε δ hne
    refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      damped_nonneg_box ν hρ _, ?_⟩
    apply le_trans _ (box_cross_small hr hM hB hK hχ hlarge.le)
    simp only [← nsmul_eq_mul (box (2*r)).card, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    exact (mul_le_of_le_one_left (ν.spinCorrelation_nonneg _)
      (pow_le_one₀ hρ.le hρ'.le)).trans
        (box_far_bound hB hrad hK hs hr hM (box_displacement hne hx hy))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
