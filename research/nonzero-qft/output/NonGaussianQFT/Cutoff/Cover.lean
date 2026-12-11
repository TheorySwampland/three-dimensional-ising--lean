module

public import NonGaussianQFT.Cutoff.Basic
public import NonGaussianQFT.Energy.Covariance

/-! A linear cost bound for clipped sums of squared translates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Clipping before squaring bounds the first factor in the difference
of squares by two. -/
private theorem clip_sq_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min 1 (a ^ 2) - min 1 (b ^ 2)) ^ 2 ≤ 4 * (a - b) ^ 2 := by
  have hdiff : |min 1 a - min 1 b| ≤ |a - b| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] using
      abs_min_sub_min_le_max 1 a 1 b
  have hsum : |min 1 a + min 1 b| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min zero_le_one ha) (le_min zero_le_one hb))]
    linarith [min_le_left (1 : ℝ) a, min_le_left (1 : ℝ) b]
  have hs {u : ℝ} (hu : 0 ≤ u) : min 1 (u ^ 2) = min 1 u ^ 2 := by
    rw [min_pow_of_nonneg zero_le_one hu, one_pow]
  rw [hs ha, hs hb, sq_sub_sq, mul_pow]
  have hsq : (min 1 a + min 1 b) ^ 2 ≤ 4 := by
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hsum 2
  exact mul_le_mul hsq (sq_le_sq.mpr hdiff) (sq_nonneg _) (by norm_num)

/-- The reverse triangle inequality in the finite Euclidean norm, obtained
by expanding the two sides and applying Cauchy–Schwarz. -/
private theorem sqrt_sum_sq_sub_le (U : Finset Site) (f g : Site → ℝ) :
    (Real.sqrt (∑ w ∈ U, f w ^ 2) - Real.sqrt (∑ w ∈ U, g w ^ 2)) ^ 2 ≤
      ∑ w ∈ U, (f w - g w) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt U f g]

private theorem clip_sum_sq_sub_le (U : Finset Site) (f g : Site → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (min 1 (c * ∑ w ∈ U, f w ^ 2) - min 1 (c * ∑ w ∈ U, g w ^ 2)) ^ 2 ≤
      4 * c * ∑ w ∈ U, (f w - g w) ^ 2 := by
  have h := clip_sq_sub_sq_le (Real.sqrt_nonneg (c * ∑ w ∈ U, f w ^ 2))
    (Real.sqrt_nonneg (c * ∑ w ∈ U, g w ^ 2))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sqrt_mul hc,
    Real.sqrt_mul hc, ← mul_sub, mul_pow, Real.sq_sqrt hc, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_sum_sq_sub_le U f g) (by positivity))

/-- Squared increments of the cover are controlled by the sum of the
individual squared increments, independently of their overlap. -/
theorem cover_sub_sq_le (ν : CriticalState) (r : ℕ) (U : Finset Site) (x y : Site) :
    (cover ν r U x - cover ν r U y) ^ 2 ≤
      4 * (64 / boxSusceptibility ν r) *
        ∑ w ∈ U, (tent (8*r) (x-w) - tent (8*r) (y-w)) ^ 2 := by
  rw [cover_apply, cover_apply]
  exact clip_sum_sq_sub_le U (fun w => tent (8*r) (x-w)) (fun w => tent (8*r) (y-w))
    (div_nonneg (by norm_num) (ν.boxSusceptibility_pos r).le)

private theorem sum_sq_le_dot (s : Finset Site) (u : Profile) :
    (∑ x ∈ s, u x ^ 2) ≤ dot u u := by
  simp only [dot_eq, ← pow_two]
  calc
    _ ≤ ∑ x ∈ s ∪ u.support, u x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
    _ = _ := (Finset.sum_subset Finset.subset_union_right fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_pow (by decide : 2 ≠ 0)]).symm

/-- Sum a pointwise estimate over the finite support of the left side.
Each term on the right can then be extended to its own full support. -/
private theorem dot_le_of_square_translate {u v : Profile} {U : Finset Site} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, u x ^ 2 ≤ c * ∑ w ∈ U, v (x - w) ^ 2) :
    dot u u ≤ c * (U.card * dot v v) := by
  rw [dot_eq]
  calc
    _ ≤ ∑ x ∈ u.support, c * ∑ w ∈ U, v (x - w) ^ 2 :=
      Finset.sum_le_sum fun x _ => by rw [← pow_two]; exact h x
    _ = c * ∑ w ∈ U, ∑ x ∈ u.support, (shift w v x) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [shift_apply]
    _ ≤ c * ∑ w ∈ U, dot (shift w v) (shift w v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => sum_sq_le_dot _ _) hc
    _ = _ := by simp only [dot_shift, Finset.sum_const, nsmul_eq_mul]

/-- The zeroth-order estimate uses that the cover takes values in `[0,1]`. -/
theorem cover_sq_le (ν : CriticalState) (r : ℕ) (U : Finset Site) (x : Site) :
    cover ν r U x ^ 2 ≤
      (64 / boxSusceptibility ν r) * ∑ w ∈ U, tent (8*r) (x-w) ^ 2 := by
  rw [pow_two]
  refine (mul_le_of_le_one_right (cover_nonneg ν r U x) (cover_le_one ν r U x)).trans ?_
  rw [cover_apply]
  exact min_le_right _ _

/-- The squared norm and each squared gradient of a cover cost at most
four times the weighted sum of the corresponding individual tent costs. -/
theorem cost_cover_le (ν : CriticalState) (r : ℕ) (U : Finset Site) :
    cost r (cover ν r U) ≤
      4 * (64 / boxSusceptibility ν r) * (U.card * cost r (tent (8*r))) := by
  let c := 4 * (64 / boxSusceptibility ν r)
  have hχ := ν.boxSusceptibility_pos r
  have hc : 0 ≤ c := by unfold c; positivity
  have hv : dot (cover ν r U) (cover ν r U) ≤ c * (U.card * dot (tent (8*r)) (tent (8*r))) := by
    apply dot_le_of_square_translate hc
    intro x
    refine (cover_sq_le ν r U x).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hg : gradientSq (cover ν r U) ≤ c * (U.card * gradientSq (tent (8*r))) := by
    simp only [gradientSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => dot_le_of_square_translate hc fun x => ?_
    rw [Finsupp.sub_apply, shift_apply]
    refine (cover_sub_sq_le ν r U (x - Pi.single i 1) x).trans_eq ?_
    change c * _ = c * _
    apply congrArg (c * ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finsupp.sub_apply, shift_apply, sub_right_comm]
  unfold cost
  refine (add_le_add hv (mul_le_mul_of_nonneg_left hg (sq_nonneg (r : ℝ)))).trans_eq ?_
  unfold c
  ring

/-- Uniform bound linear in the number of centers, without any
separation assumption on the family of tents. -/
theorem exists_cost_cover (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ U : Finset Site,
      cost r (cover ν r U) ≤ C * ((r : ℝ) ^ 3 / boxSusceptibility ν r) * U.card := by
  refine ⟨4 * 64 * 81 * (8 ^ 3 + 8), by norm_num, ?_⟩
  intro r hr U
  have hχ := ν.boxSusceptibility_pos r
  refine (cost_cover_le ν r U).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cost_tent_le (8*r) r (by positivity)) (Nat.cast_nonneg U.card)) (by positivity)).trans_eq ?_
  push_cast
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
