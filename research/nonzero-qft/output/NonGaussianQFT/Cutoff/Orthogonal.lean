module

public import NonGaussianQFT.Annulus.Basic
public import NonGaussianQFT.Cutoff.OrthogonalSum
import NonGaussianQFT.Energy.Smooth

/-! The weighted sum of cutoff energies on geometric scales. For a pair
of radii `r ≤ T` we smooth at `b = r (T/r)^(1/4)`, which is an integer
radius on this scale sequence. This choice gives a summable geometric
bound even with the additional factor `L` in each scale weight. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The squared smoothing error cancels exactly the power of `d` in
the ratio of weights. -/
private theorem weight_cancellation {r b T d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (n : ℕ) (hb : b = r * (d^4)^n) (hT : T = r * (d^16)^n) (L : ℝ) :
    (b / T)^2 * (d^24 * L)^n = L^n := by
  have h : T = b * (d^12)^n := by
    rw [hT, hb, mul_assoc, ← mul_pow, ← pow_add]
  have hb' : 0 < b := by rw [hb]; positivity
  have he : b / T = (1 / d^12)^n := by
    rw [h, div_pow, one_pow]
    field_simp
  rw [he, ← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]
  congr 1
  field_simp

private theorem weight_decay {d L : ℝ} (hd : 2 ≤ d) (hL : 1 ≤ L) (hL' : L ≤ 2)
    (n : ℕ) : (1/d^4)^n * L^n ≤ ((1/2 : ℝ)^n)^2 := by
  have hd' : 0 < d := by linarith
  have hL₀ : 0 < L := by linarith
  rw [← mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith only [hL', pow_le_pow_left₀ (by norm_num) hd 4]

/-- The two denominators from the smoothing estimate, after normalizing
by the reference susceptibility `S`. The factors `p,q` are the large-
and small-radius weights respectively. -/
private theorem smooth_factor {R B T S C H p q a β z : ℝ}
    (hS : 0 < S) (hR : 0 < R) (hB : 0 < B) (hT : 0 < T)
    (hC : 0 < C) (hH : 0 < H) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hr : S ≤ C * q * R) (ht : S ≤ C * p * T) (hb : S / B ≤ H * a * (S / R))
    (ha' : a ≤ z^2) (hβ : a * β^2 * q ≤ z^2 * p) :
    1 / (B * T) + β^2 / (R * B) ≤ 2 * H * C^2 * z^2 * (p * q) / S^2 := by
  have hr' := (div_le_iff₀ hR).mpr hr
  have ht' := (div_le_iff₀ hT).mpr ht
  rw [le_div_iff₀ (sq_pos_of_pos hS)]
  calc
    _ = S/B * (S/T + β^2 * (S/R)) := by field_simp
    _ ≤ H * a * (C*q) * (C*p + β^2 * (C*q)) :=
      mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left hr' (by positivity)))
        (add_le_add ht' (mul_le_mul_of_nonneg_left hr' (sq_nonneg _)))
        (by positivity) (by positivity)
    _ = H*C^2*q * (a*p + a*β^2*q) := by ring
    _ ≤ H*C^2*q * (z^2*p + z^2*p) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right ha' hp) hβ) (by positivity)
    _ = _ := by ring

/-- Use a constant larger than the square root and Young's inequality
to replace a product of nonnegative energies by their sum. -/
private theorem pair_of_square {x A S z P Q : ℝ} (hA : 0 ≤ A) (hS : 0 < S)
    (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : x^2 ≤ A * z^2 * (P * Q) / S^2) :
    x ≤ (1 + A) / S * z * (P + Q) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hA' : A ≤ (1 + A)^2 := by linarith only [sq_nonneg A, hA]
  have hPQ : P*Q ≤ (P+Q)^2 := by
    linarith only [sq_nonneg P, sq_nonneg Q, mul_nonneg hP hQ]
  refine h.trans ?_
  calc
    _ ≤ (1 + A)^2 * z^2 * (P + Q)^2 / S^2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, div_pow]; ring

/-- Pick an integer intermediate radius and estimate both terms of the
smoothing bound at once. The gap `n` counts the number of scale steps. -/
private theorem exists_middle {ν : CriticalState} {S C H p q L : ℝ}
    (hS : 0 < S) (hC : 0 < C) (hH : 0 < H) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlinear : ∀ r b : ℕ, 0 < r → r ≤ b →
      boxSusceptibility ν r / (r : ℝ) ≤ H * (boxSusceptibility ν b / (b : ℝ)))
    {d r T : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (n : ℕ) (hT : r * d^(16*n) = T)
    (hL : 1 ≤ L) (hL' : L ≤ 2) (hw : q = ((d : ℝ)^24 * L)^n * p)
    (hsmall : S ≤ C * q * boxSusceptibility ν r)
    (hlarge : S ≤ C * p * boxSusceptibility ν T) :
    ∃ b : ℕ, r ≤ b ∧ b ≤ T ∧
      1 / (boxSusceptibility ν b * boxSusceptibility ν T) +
        ((b : ℝ) / T)^2 / (boxSusceptibility ν r * boxSusceptibility ν b) ≤
      2 * H * C^2 * ((1/2 : ℝ)^n)^2 * (p * q) / S^2 := by
  let b := r * d^(4*n)
  have hd₀ : 0 < d := by omega
  have hrb : r ≤ b := Nat.le_mul_of_pos_right _ (Nat.pow_pos hd₀)
  have hbT : b ≤ T := by
    rw [← hT]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd₀ (by omega))
  refine ⟨b, hrb, hbT, ?_⟩
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₁ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have heb : (b : ℝ) = r * ((d : ℝ)^4)^n := by simp only [b, Nat.cast_mul, Nat.cast_pow, pow_mul]
  have heT : (T : ℝ) = r * ((d : ℝ)^16)^n := by
    rw [← hT, Nat.cast_mul, Nat.cast_pow, pow_mul]
  let a := (1 / (d : ℝ)^4)^n
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hχr := ν.boxSusceptibility_pos r
  have hχb := ν.boxSusceptibility_pos b
  have hratio : S / boxSusceptibility ν b ≤ H * a * (S / boxSusceptibility ν r) := by
    have hlin := hlinear r b hr hrb
    rw [heb] at hlin
    dsimp only [a]
    rw [div_pow, one_pow]
    field_simp at hlin ⊢
    linarith only [hlin]
  have hdec := weight_decay hd' hL hL' n
  have ha' : a ≤ ((1/2 : ℝ)^n)^2 :=
    (le_mul_of_one_le_right ha (one_le_pow₀ hL)).trans hdec
  refine smooth_factor hS hχr hχb (ν.boxSusceptibility_pos T) hC hH hp hq ha
    hsmall hlarge hratio ha' ?_
  rw [hw, mul_assoc, ← mul_assoc (((b : ℝ) / T)^2),
    weight_cancellation hr' hd₁ n heb heT, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdec hp

/-- Uniform almost orthogonality for a sum of profiles on the geometric
shell sequence. The number of shells and their common ratio are arbitrary. -/
theorem exists_energy_sum_le (ν : CriticalState) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d t N : ℕ, 2 ≤ d → 0 < t → ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C * w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ u : ℕ → Profile, energy ν (∑ j ∈ Finset.range N, u j) ≤
        K / boxSusceptibility ν s * ∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (u j) := by
  have h := ν.hasEnergyBound
  obtain ⟨H, hH, hlinear⟩ := h.exists_susceptibility_linear_ratio ν.selectionMMS
  obtain ⟨D, hD, hsmooth⟩ := h.exists_cross_cost_bound
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let A := 2 * D * H * C^2
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨6 * (1 + A), by positivity, ?_⟩
  intro d t N hd ht L hL hL' s w hrec u
  have hd₀ : 0 < d := by omega
  have hw : 0 < w := mul_pos (by positivity) (zero_lt_one.trans_le hL)
  have hS := ν.boxSusceptibility_pos s
  let P := fun j => w^(j+1) * cost (rad d t N (j+1)) (u j)
  have hP (j : ℕ) : 0 ≤ P j := mul_nonneg (pow_nonneg hw.le _) (cost_nonneg _ _)
  rw [mul_div_assoc]
  refine energy_sum_le_of_cross h N u P hP (by positivity) ?_
  intro i j hij hj
  have hratio : rad d t N (j+1) * d^(16*(j-i)) = rad d t N (i+1) := by
    simpa only [Nat.succ_sub_succ_eq_sub] using rad_mul d t (Nat.succ_le_succ hij) hj
  have hweights : w^(j+1) = w^(j-i) * w^(i+1) := by
    rw [← pow_add, show j-i+(i+1) = j+1 by omega]
  have hr := rad_pos hd₀ ht N (j+1)
  obtain ⟨b, hrb, hbT, hfactor⟩ := exists_middle hS hC' hH
    (pow_nonneg hw.le (i+1)) (pow_nonneg hw.le (j+1)) hlinear hd hr (j-i) hratio hL hL'
    hweights (hrec _ hj) (hrec _ (by omega : i+1 ≤ N))
  apply pair_of_square hA.le hS (by positivity) (hP i) (hP j)
  refine (hsmooth _ b _ hr hrb hbT (u j) (u i)).trans ?_
  refine (mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg (mul_nonneg hD.le (cost_nonneg _ _)) (cost_nonneg _ _))).trans_eq ?_
  dsimp only [A, P]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
