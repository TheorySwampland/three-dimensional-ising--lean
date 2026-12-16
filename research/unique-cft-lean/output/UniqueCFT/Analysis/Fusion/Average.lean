module

public import UniqueCFT.Analysis.Fusion.Paired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordered almost-orthogonality of signed tests. A shift by half
an index removes the diagonal term in the first bound. In the second
bound a collision of the two maxima requires one of the last two
indices to have the first maximum as its value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

variable {Ω : Type*} {m : ℕ}

private theorem square_sum (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin m → Ω → ℝ) :
    L ((∑ i, X i)^2) = ∑ i, ∑ j, L (X i * X j) := by
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]

private theorem positive_square (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : Monotone L)
    (X : Fin m → Ω → ℝ) (c : ℝ) :
    0 ≤ (∑ i, ∑ j, L (X i * X j)) - 2*c * (∑ i, L (X i)) + c^2 * L 1 := by
  let Z := ∑ i, X i
  have hs : (Z - c • (1 : Ω → ℝ))^2 =
      Z^2 - (2*c) • Z + (c^2) • (1 : Ω → ℝ) := by
    funext ω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring
  have hn : 0 ≤ L ((Z - c • (1 : Ω → ℝ))^2) :=
    (map_zero L).symm.le.trans (hL fun ω => sq_nonneg ((Z - c • (1 : Ω → ℝ)) ω))
  rw [hs, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show Z = ∑ i, X i from rfl, square_sum, map_sum] at hn
  exact hn

theorem paired_upper (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : Monotone L)
    (X : Fin m → Ω → ℝ) (hm : 0 < m) {C ε : ℝ} (_hc : 0 ≤ C) (he : 0 ≤ ε)
    (hdiag : ∀ i, L (X i ^ 2) ≤ C)
    (hpair : ∀ i j, i < j → L (X i * X j) ≤ L (X i) + ε) :
    L (paired X) ≤ L 1 + ε + C / m := by
  have hbound (i j : Fin m) : L (X i * X j) ≤
      L (X i) + L (X j) - L (X (max i j)) + ε + (if i = j then C - L (X i) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [max_eq_right h.le, ite_eq_right h.ne]
      linarith only [hpair i j h]
    · rw [max_self, ite_eq_left rfl, ← sq]
      linarith only [hdiag i, he]
    · rw [max_eq_left h.le, ite_eq_right h.ne', mul_comm]
      linarith only [hpair j i h]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hbound i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hu
  have hM : 0 ≤ L 1 := (map_zero L).symm.le.trans (hL zero_le_one)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : ((m : ℝ) - 1/2)^2 * L 1 ≤ (m : ℝ)^2 * L 1 :=
    mul_le_mul_of_nonneg_right (by linarith only [hm']) hM
  have hq := positive_square L hL X ((m : ℝ) - 1/2)
  rw [paired, map_smul, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  simp only [map_sum]
  have hc' : C / (m : ℝ) * (m : ℝ)^2 = m * C := by field_simp
  linarith only [hu, hq, ht, hc']

private theorem variance_entry (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hM : 0 ≤ L 1)
    (X : Fin m → Ω → ℝ) {C ε : ℝ}
    (hdiag : ∀ i, L (X i ^ 2) ≤ C)
    (hpair : ∀ i j, i < j → L (X i * X j) ≤ L (X i) + ε)
    (hfirst : ∀ i, L 1 - ε ≤ L (X i)) (i j : Fin m) :
    L ((X i - 1) * (X j - 1)) ≤ 2*ε + (if i=j then C + L 1 else 0) := by
  rw [mul_sub, sub_mul, one_mul, mul_one, map_sub, map_sub, map_sub]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne]
    linarith only [hpair i j h, hfirst j]
  · rw [ite_eq_left rfl, ← sq]
    linarith only [hdiag i, hfirst i, hM]
  · rw [ite_eq_right h.ne', mul_comm]
    linarith only [hpair j i h, hfirst i]

private theorem paired_shift (hm : 0 < m) (X : Fin m → Ω → ℝ) :
    paired X - 1 = paired (fun i => X i - 1) := by
  unfold paired
  simp only [Finset.sum_sub_distrib, smul_sub]
  have h : (((m : ℝ)^2)⁻¹) • (∑ _i : Fin m, ∑ _j : Fin m, (1 : Ω → ℝ)) = 1 := by
    funext ω
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.one_apply, smul_eq_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h]

theorem paired_variance (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : Monotone L)
    (X : Fin m → Ω → ℝ) (hm : 0 < m) {C ε : ℝ} (hc : 0 ≤ C) (_he : 0 ≤ ε)
    (hdiag : ∀ i, L (X i ^ 2) ≤ C)
    (hpair : ∀ i j, i < j → L (X i * X j) ≤ L (X i) + ε)
    (hfirst : ∀ i, L 1 - ε ≤ L (X i)) :
    L ((paired X - 1)^2) ≤ 2*ε + 2*(C + L 1)/m := by
  let Y (i : Fin m) := X i - 1
  let D := C + L 1
  have hM : 0 ≤ L 1 := (map_zero L).symm.le.trans (hL zero_le_one)
  have hD : 0 ≤ D := add_nonneg hc hM
  have hbound (i j k : Fin m) : L (Y i * Y (max j k)) ≤
      2*ε + (if i = j then D else 0) + (if i = k then D else 0) := by
    refine (variance_entry L hM X hdiag hpair hfirst i (max j k)).trans ?_
    change 2*ε + (if i = max j k then D else 0) ≤ _
    rcases le_total j k with h | h
    · rw [max_eq_right h, add_right_comm]
      apply le_add_of_nonneg_right
      split
      · exact hD
      · exact le_rfl
    · rw [max_eq_left h]
      apply le_add_of_nonneg_right
      split
      · exact hD
      · exact le_rfl
  have hu (i : Fin m) : (∑ j, ∑ k, L (Y i * Y (max j k))) ≤
      (m : ℝ)^2 * (2*ε) + 2*m*D := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hbound i j k).trans_eq ?_
    simp [Finset.sum_add_distrib]
    ring
  let Z := ∑ i : Fin m, ∑ j : Fin m, Y (max i j)
  have hs : L (Z^2) ≤ (m : ℝ)^2 * ((m : ℝ)^2 * (2*ε) + 2*m*D) := by
    unfold Z
    rw [sq]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hu (max i j)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [paired_shift hm X]
  have heq : (paired Y)^2 = (((m : ℝ)^2)⁻¹)^2 • Z^2 := by
    change ((((m : ℝ)^2)⁻¹) • Z)^2 = _
    funext ω
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  change L ((paired Y)^2) ≤ _
  rw [heq, map_smul, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  unfold D
  field_simp

end UniqueCFT.Fusion
end
