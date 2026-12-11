module

public import NonGaussianQFT.Annulus.Basic

/-!
# Geometric estimates for a window of annuli

Skip the first `n` scales and use the next `n` as the marked shells.
The initial gap pays both for a square-root displacement and for a sum of
relative radii. The gap between successive shells controls the accumulated
error from earlier marks even if their avoidance probabilities halve at
every step.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- Radius of the `j`-th shell after skipping `n` outer shells. -/
def window (d t N n j : ℕ) : ℕ := rad d t N (n+j+1)

variable {d t N n j : ℕ}

private theorem rad_gap (hd : 2 ≤ d) {i : ℕ} (hij : i < j) (hj : j ≤ N) :
    512 * d * rad d t N j ≤ rad d t N i := by
  have h : 512 * d ≤ d ^ (16 * (j - i)) := by
    calc
      _ ≤ d^9 * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hd 9)
      _ = d^10 := (pow_succ d 9).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mul_comm, ← rad_mul d t hij.le hj]
  exact Nat.mul_le_mul_left _ h

/-- Each shell is far from the outer scale and from every earlier shell. -/
theorem window_geometry (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) (hj : j < n) :
    0 < window d t N n j ∧ 512 * window d t N n j ≤ rad d t N 0 ∧
    ∀ l < j, 8 * window d t N n j ≤ window d t N n l := by
  refine ⟨rad_pos (by omega) ht _ _, ?_, fun l hl => ?_⟩
  · exact (Nat.mul_le_mul_right _ (show 512 ≤ 512*d by omega)).trans
      (rad_gap hd (by omega) (by omega))
  · exact (Nat.mul_le_mul_right _ (show 8 ≤ 512*d by omega)).trans
      (rad_gap hd (by omega) (by omega))

/-- A uniform square bound for all radii in the chosen window. -/
private theorem window_square (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) (hj : j < n) :
    (4 : ℝ) * window d t N n j / rad d t N 0 ≤ (1 / (2^n * (d : ℝ)))^2 := by
  have hd' : 0 < d := by omega
  have hs := rad_pos hd' ht N 0
  have hpow : 4 * (2^n * d)^2 ≤ d^(16*(n+j+1)) := by
    calc
      _ ≤ d^2 * (d^n * d)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hd 2)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right d (Nat.pow_le_pow_left hd n)) 2)
      _ = d^(2+(n+1)*2) := by rw [← pow_succ, ← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hd' (by omega)
  have hnat : 4 * window d t N n j * (2^n * d)^2 ≤ rad d t N 0 := by
    rw [mul_comm 4, mul_assoc]
    refine (Nat.mul_le_mul_left _ hpow).trans_eq ?_
    simpa only [window, Nat.sub_zero] using
      rad_mul (N := N) (i := 0) (j := n+j+1) d t (by omega) (by omega)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hnat

/-- The full window has exponentially small total relative radius. -/
theorem window_sum (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) :
    (∑ l ∈ Finset.range n, (window d t N n l : ℝ) / rad d t N 0) ≤ (1/2 : ℝ)^n / d := by
  have hd' : 0 < d := by omega
  have hsize : (n : ℝ) ≤ 2^n * (d : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ hd')
  have hbound (l : ℕ) (hl : l ∈ Finset.range n) :
      (window d t N n l : ℝ) / rad d t N 0 ≤ (1 / (2^n * (d : ℝ)))^2 := by
    refine le_trans ?_ (window_square hd ht hn (Finset.mem_range.mp hl))
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
  have h := Finset.sum_le_card_nsmul _ _ _ hbound
  rw [nsmul_eq_mul, Finset.card_range] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hsize (sq_nonneg _)).trans_eq ?_)
  rw [one_div_pow 2 n, div_div]
  field_simp

variable {p : ℕ → ℝ}

/-- At one step, divide the preceding weighted error plus the new mass by
at least `4d`. This absorbs the factor two from the lower bound on survival. -/
theorem window_weighted_sum (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) (hj : j < n)
    (hp : ∀ l, 0 ≤ p l) (hhalf : ∀ l < j, p l / 2 ≤ p (l+1)) :
    (∑ l ∈ Finset.range j, p l * ((window d t N n j : ℝ) / window d t N n l)) ≤ p j / d := by
  have hd' : 0 < d := by omega
  induction j with
  | zero => simpa using div_nonneg (hp 0) (Nat.cast_nonneg (α := ℝ) d)
  | succ j ih =>
    let r := window d t N n
    have hr : 0 < (r j : ℝ) := Nat.cast_pos.mpr (rad_pos hd' ht _ _)
    have hgap : 4 * d * r (j+1) ≤ r j := by
      refine (Nat.mul_le_mul_right _ (show 4*d ≤ 512*d by omega)).trans ?_
      exact rad_gap hd (by omega) (by omega)
    have hratio : (r (j+1) : ℝ) / r j ≤ 1 / (4*d : ℝ) := by
      rw [div_le_div_iff₀ hr (by positivity), one_mul, mul_comm]
      exact_mod_cast hgap
    have hprev := ih (by omega) (fun l hl => hhalf l (by omega))
    have hadd := add_le_add hprev (le_refl (p j))
    calc
      _ = ((∑ l ∈ Finset.range j, p l * ((r j : ℝ) / r l)) + p j) *
          ((r (j+1) : ℝ) / r j) := by
        rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]
        refine congrArg (· + p j * ((r (j+1) : ℝ) / r j)) (Finset.sum_congr rfl fun l _ => ?_)
        change p l * ((r (j+1) : ℝ) / r l) = _
        field_simp
      _ ≤ (p j / d + p j) * (1 / (4*d : ℝ)) :=
        mul_le_mul hadd hratio (by positivity)
          (add_nonneg (div_nonneg (hp j) (Nat.cast_nonneg _)) (hp j))
      _ ≤ _ := by
        have hle := div_le_self (hp j) (show 1 ≤ (d : ℝ) by exact_mod_cast hd')
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) d),
          mul_le_mul_of_nonneg_right (hhalf j (by omega)) (Nat.cast_nonneg (α := ℝ) d)]

private theorem half_power_le (hj : j < n) (hp : ∀ l, 0 ≤ p l)
    (hhalf : ∀ l < j, p l / 2 ≤ p (l+1)) :
    p 0 * (1/2 : ℝ)^n ≤ p j := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le)
    (hp 0)).trans ?_
  clear hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_one_div]
    exact (div_le_div_of_nonneg_right (ih fun l hl => hhalf l (by omega)) (by norm_num)).trans
      (hhalf j (by omega))

/-- The square-root cost of a displacement is small relative to the current mass. -/
theorem window_sqrt (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) (hj : j < n)
    (hp : ∀ l, 0 ≤ p l) (hhalf : ∀ l < j, p l / 2 ≤ p (l+1)) :
    p 0 * Real.sqrt ((4 : ℝ) * window d t N n j / rad d t N 0) ≤ p j / d := by
  have h := Real.sqrt_le_iff.mpr ⟨by positivity, window_square hd ht hn hj⟩
  refine (mul_le_mul_of_nonneg_left h (hp 0)).trans ?_
  rw [div_mul_eq_div_div, ← one_div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (half_power_le hj hp hhalf) (Nat.cast_nonneg _)

/-- The total cost of earlier relative radii is also small relative to the current mass. -/
theorem window_prefix_sum (hd : 2 ≤ d) (ht : 0 < t) (hn : 2*n ≤ N) (hj : j < n)
    (hp : ∀ l, 0 ≤ p l) (hhalf : ∀ l < j, p l / 2 ≤ p (l+1)) :
    p 0 * (∑ l ∈ Finset.range j, (window d t N n l : ℝ) / rad d t N 0) ≤ p j / d := by
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
    (fun _ _ _ => by positivity)).trans (window_sum hd ht hn)
  refine (mul_le_mul_of_nonneg_left h (hp 0)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (half_power_le hj hp hhalf) (Nat.cast_nonneg _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
