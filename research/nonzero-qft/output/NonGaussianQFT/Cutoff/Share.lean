module

public import NonGaussianQFT.Cutoff.ShareStep
import NonGaussianQFT.Energy.Covariance

/-! Sum the costs of the successive clipped layers. The gradient weight
drops geometrically, so the contribution of the preceding partial sum is
absorbed by the weighted Dirichlet costs of the individual layers. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem gradient_add_le (u v : Profile) :
    gradientSq (u + v) ≤ 2 * (gradientSq u + gradientSq v) := by
  have hd (a b : Profile) : dot (a + b) (a + b) ≤ 2 * (dot a a + dot b b) := by
    have hp := dot_nonneg (a - b)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hp ⊢
    linarith only [hp]
  unfold gradientSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add (shift (Pi.single i 1)), add_sub_add_comm]
  exact hd _ _

/-- With a weight decreasing by at least a factor of four, the sum of
preceding gradients costs at most the sum of the gradients of the layers.
The boundary term at the last index is nonnegative and can be dropped. -/
private theorem prefix_gradient_le (N : ℕ) (b : ℕ → Profile) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hdec : ∀ j < N, 4 * q (j+1) ≤ q j) :
    (∑ j ∈ Finset.range N, q (j+1) * gradientSq (∑ l ∈ Finset.range j, b l)) ≤
      ∑ j ∈ Finset.range N, q (j+1) * gradientSq (b j) := by
  let p (j : ℕ) := ∑ l ∈ Finset.range j, b l
  let F (j : ℕ) := q j * gradientSq (p j) / 2
  have hstep (j : ℕ) (hj : j ∈ Finset.range N) :
      q (j+1) * gradientSq (p j) + (F (j+1) - F j) ≤ q (j+1) * gradientSq (b j) := by
    have hsum : p (j + 1) = p j + b j := Finset.sum_range_succ b j
    dsimp only [F]
    rw [hsum]
    linarith only [mul_le_mul_of_nonneg_left (gradient_add_le (p j) (b j)) (hq (j + 1)),
      mul_le_mul_of_nonneg_right (hdec j (Finset.mem_range.mp hj)) (gradientSq_nonneg (p j))]
  have h := Finset.sum_le_sum hstep
  have h₀ : F 0 = 0 := by simp [F, p, gradientSq]
  have hN : 0 ≤ F N := div_nonneg (mul_nonneg (hq N) (gradientSq_nonneg _)) (by norm_num)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub F, h₀, sub_zero] at h
  exact (le_add_of_nonneg_right hN).trans h

private theorem gradient_weight_step {d t N j : ℕ} (hd : 2 ≤ d) (hj : j < N)
    {L : ℝ} (hL : 1 ≤ L) (hL' : L ≤ 2) :
    let w := (d : ℝ) ^ 24 * L
    4 * (w ^ (j+1) * (rad d t N (j+1) : ℝ)^2) ≤ w ^ j * (rad d t N j : ℝ)^2 := by
  intro w
  have hs : (rad d t N j : ℝ) = (rad d t N (j+1) : ℝ) * (d : ℝ)^16 := by
    have he := rad_mul d t (Nat.le_succ j) hj
    rw [show j.succ - j = 1 by omega, Nat.mul_one] at he
    exact_mod_cast he.symm
  have hpow : 4 * L ≤ (d : ℝ)^8 := calc
    _ ≤ (2 : ℝ)^8 := by linarith
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _
  have hw : 0 ≤ w := mul_nonneg (by positivity) (zero_le_one.trans hL)
  calc
    _ = w ^ j * (rad d t N (j+1) : ℝ)^2 * (d : ℝ)^24 * (4 * L) := by
      rw [pow_succ]
      unfold w
      ring
    _ ≤ w ^ j * (rad d t N (j+1) : ℝ)^2 * (d : ℝ)^24 * (d : ℝ)^8 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [hs]; ring

/-- Uniform weighted cost of the allocated pieces of a translated tent.
The target may be arbitrary, and the profiles need only be nonnegative. -/
theorem exists_piece_cost_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d t N : ℕ, 2 ≤ d → 0 < t → ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      ∀ (a : Site) (b : ℕ → Profile) (T : ℝ), (∀ j < N, ∀ x, 0 ≤ b j x) →
        (∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1))
          (piece (shift a (tent s)) b T j)) ≤
          C * ∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (b j) := by
  refine ⟨9, by norm_num, ?_⟩
  intro d t N hd ht L hL hL' s w a b T hb
  have hd' : 0 < d := by omega
  have hs : 0 < s := rad_pos hd' ht N 0
  have hw : 0 ≤ w := mul_nonneg (by positivity) (zero_le_one.trans hL)
  let q (j : ℕ) := w ^ j * (rad d t N j : ℝ) ^ 2
  let B (j : ℕ) := w^(j+1) * cost (rad d t N (j+1)) (b j)
  let P (j : ℕ) := q (j+1) * gradientSq (∑ l ∈ Finset.range j, b l)
  have hq (j : ℕ) : 0 ≤ q j := by unfold q; positivity
  have hp : (∑ j ∈ Finset.range N, P j) ≤ ∑ j ∈ Finset.range N, B j := by
    refine (prefix_gradient_le N b q hq (fun j hj => gradient_weight_step hd hj hL hL')).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [q, B, cost]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (dot_nonneg (b j))) (pow_nonneg hw _)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (7 * B j + 2 * P j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hr : rad d t N (j+1) ≤ s := rad_antitone hd' t N (Nat.zero_le _)
      refine (mul_le_mul_of_nonneg_left
        (piece_cost_le hs hr a b T j (hb j (Finset.mem_range.mp hj))) (pow_nonneg hw (j+1))).trans_eq ?_
      dsimp only [B, P, q]
      ring
    _ ≤ 9 * ∑ j ∈ Finset.range N, B j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hp]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
