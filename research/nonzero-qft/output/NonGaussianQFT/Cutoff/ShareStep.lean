module

public import NonGaussianQFT.Cutoff.Basic
import NonGaussianQFT.Energy.Covariance

/-! Cost of allocating one layer of a cutoff. The slope of the clipped
share is bounded by the larger of the slope of the new layer and that of
the preceding sum. Multiplication by the outer tent contributes one more
term proportional to the squared mass of the new layer. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem sum_sq_le_dot (S : Finset Site) (v : Profile) :
    (∑ x ∈ S, v x ^ 2) ≤ dot v v := by
  rw [dot_eq]
  simp only [← sq]
  calc
    _ = ∑ x ∈ S ∩ v.support, v x ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hx hn => ?_
      rw [Finsupp.notMem_support_iff.mp (fun h => hn (Finset.mem_inter.mpr ⟨hx, h⟩))]
      norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ => sq_nonneg _

private theorem share_bounds {b : ℕ → Profile} {j : ℕ} (hb : ∀ x, 0 ≤ b j x)
    (T : ℝ) (x : Site) : 0 ≤ share b T j x ∧ share b T j x ≤ b j x :=
  ⟨le_min (hb x) (le_max_left _ _), min_le_left _ _⟩

private theorem share_slope_sq (b : ℕ → Profile) (T : ℝ) (j : ℕ) (x y : Site) :
    (share b T j y - share b T j x) ^ 2 ≤ (b j y - b j x) ^ 2 +
      ((∑ l ∈ Finset.range j, b l) y - (∑ l ∈ Finset.range j, b l) x) ^ 2 := by
  let p := ∑ l ∈ Finset.range j, b l
  have hrem : |max 0 (T - p y) - max 0 (T - p x)| ≤ |p y - p x| := by
    rw [max_comm 0, max_comm 0]
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm (p x)] using
      abs_max_sub_max_le_abs (T - p y) (T - p x) 0
  have hle : |share b T j y - share b T j x| ≤ max |b j y - b j x| |p y - p x| := by
    unfold share
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max le_rfl ?_)
    simpa only [p, Finsupp.finsetSum_apply] using hrem
  rcases le_total |b j y - b j x| |p y - p x| with hp | hp
  · rw [max_eq_right hp] at hle
    exact (sq_le_sq.mpr hle).trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [max_eq_left hp] at hle
    exact (sq_le_sq.mpr hle).trans (le_add_of_nonneg_right (sq_nonneg _))

private def stepDiff (i : Fin 3) (v : Profile) : Profile := shift (Pi.single i 1) v - v

private theorem piece_slope_sq {s : ℕ} (hs : 0 < s) (a : Site) (b : ℕ → Profile)
    (T : ℝ) (j : ℕ) (hb : ∀ x, 0 ≤ b j x) (i : Fin 3) (x : Site) :
    (stepDiff i (piece (shift a (tent s)) b T j) x) ^ 2 ≤
      2 * (stepDiff i (b j) x) ^ 2 +
      2 * (stepDiff i (∑ l ∈ Finset.range j, b l) x) ^ 2 +
      2 * (1 / (s : ℝ)) ^ 2 * (b j x) ^ 2 := by
  let y := x - Pi.single i (1 : ℤ)
  let v := shift a (tent s)
  have hv : 0 ≤ v y := by simp only [v, shift_apply]; exact tent_nonneg _ _
  have hv' : v y ≤ 1 := by simp only [v, shift_apply]; exact tent_le_one _ _
  have hd : |v y - v x| ≤ 1 / (s : ℝ) := by
    simp only [v, y, shift_apply]
    rw [sub_right_comm]
    exact abs_tent_step_le hs i (x - a)
  have h₁ := (mul_le_of_le_one_left (sq_nonneg (share b T j y - share b T j x))
    (show (v y) ^ 2 ≤ 1 from pow_le_one₀ hv hv')).trans (share_slope_sq b T j x y)
  obtain ⟨hlo, hhi⟩ := share_bounds hb T x
  have h₂ := mul_le_mul (sq_le_sq.mpr (hd.trans (le_abs_self _)))
    (pow_le_pow_left₀ hlo hhi 2) (sq_nonneg _) (sq_nonneg _)
  have he : stepDiff i (piece v b T j) x =
      v y * (share b T j y - share b T j x) + (v y - v x) * share b T j x := by
    rw [stepDiff, Finsupp.sub_apply, shift_apply, piece_apply, piece_apply]
    dsimp only [y]
    ring
  rw [he]
  refine add_sq_le.trans ?_
  rw [mul_pow, mul_pow]
  change _ ≤ 2 * (b j y - b j x) ^ 2 +
    2 * ((∑ l ∈ Finset.range j, b l) y - (∑ l ∈ Finset.range j, b l) x) ^ 2 + _
  linarith only [h₁, h₂]

private theorem piece_gradient_le {s : ℕ} (hs : 0 < s) (a : Site) (b : ℕ → Profile)
    (T : ℝ) (j : ℕ) (hb : ∀ x, 0 ≤ b j x) :
    gradientSq (piece (shift a (tent s)) b T j) ≤
      2 * gradientSq (b j) + 2 * gradientSq (∑ l ∈ Finset.range j, b l) +
      6 * (1 / (s : ℝ)) ^ 2 * dot (b j) (b j) := by
  let p := ∑ l ∈ Finset.range j, b l
  let v := piece (shift a (tent s)) b T j
  calc
    _ ≤ ∑ i : Fin 3, (2 * dot (stepDiff i (b j)) (stepDiff i (b j)) +
        2 * dot (stepDiff i p) (stepDiff i p) + 2 * (1 / (s : ℝ)) ^ 2 * dot (b j) (b j)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change dot (stepDiff i v) (stepDiff i v) ≤ _
      rw [dot_eq]
      simp only [← sq]
      refine (Finset.sum_le_sum fun x _ => piece_slope_sq hs a b T j hb i x).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (sum_sq_le_dot _ _) (by norm_num))
          (mul_le_mul_of_nonneg_left (sum_sq_le_dot _ _) (by norm_num)))
        (mul_le_mul_of_nonneg_left (sum_sq_le_dot _ _) (by positivity))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, stepDiff,
        gradientSq, p]
      ring

private theorem piece_dot_le (s : ℕ) (a : Site) (b : ℕ → Profile) (T : ℝ)
    (j : ℕ) (hb : ∀ x, 0 ≤ b j x) :
    let v := piece (shift a (tent s)) b T j
    dot v v ≤ dot (b j) (b j) := by
  intro v
  rw [dot_eq]
  refine le_trans ?_ (sum_sq_le_dot v.support (b j))
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨hlo, hhi⟩ := share_bounds hb T x
  simp only [v, piece_apply, shift_apply, ← sq]
  exact pow_le_pow_left₀ (mul_nonneg (tent_nonneg _ _) hlo)
    ((mul_le_of_le_one_left hlo (tent_le_one _ _)).trans hhi) _

/-- The cutoff pays the full mass and gradient of the current layer and
a gradient correction from the preceding partial sum. -/
theorem piece_cost_le {s r : ℕ} (hs : 0 < s) (hr : r ≤ s) (a : Site) (b : ℕ → Profile)
    (T : ℝ) (j : ℕ) (hb : ∀ x, 0 ≤ b j x) :
    cost r (piece (shift a (tent s)) b T j) ≤ 7 * cost r (b j) +
      2 * (r : ℝ) ^ 2 * gradientSq (∑ l ∈ Finset.range j, b l) := by
  have hr' : (r : ℝ) ^ 2 * (1 / (s : ℝ)) ^ 2 ≤ 1 := by
    rw [← mul_pow, ← mul_div_assoc, mul_one]
    exact pow_le_one₀ (by positivity) ((div_le_one (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hr))
  have hmass := mul_le_of_le_one_left (dot_nonneg (b j)) hr'
  have hgrad := mul_le_mul_of_nonneg_left (piece_gradient_le hs a b T j hb) (sq_nonneg (r : ℝ))
  unfold cost
  linarith only [piece_dot_le s a b T j hb, hmass, hgrad,
    mul_nonneg (sq_nonneg (r : ℝ)) (gradientSq_nonneg (b j))]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
