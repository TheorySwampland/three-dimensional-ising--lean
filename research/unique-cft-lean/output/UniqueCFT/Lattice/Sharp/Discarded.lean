module

public import UniqueCFT.Lattice.Sharp.Cell

/-!
# Discarded overlap from second-moment rows

Place the missing cell projection on the first spin in one factor and
on the second spin in the other. The replica average then contracts a
matrix of row increments with its transpose. This avoids any regularity
requirement on the test of the original spin configurations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open scoped RealInnerProductSpace
open UniqueCFT.Observation

variable {ι κ Ω E : Type*} [Fintype ι] [Fintype Ω] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (π : ι → κ)

/-- Row error of a kernel on one finite site set. -/
def rowError (C : ι → ι → ℝ) (i j : ι) : ℝ :=
  C i j - cellMean π (fun k => C k j) i

/-- Uncentered second moment of two site observables. -/
def pairKernel (p : Ω → ℝ) (X : ι → Ω → ℝ) (i j : ι) : ℝ :=
  ∑ σ, p σ * X i σ * X j σ

theorem cellMean_mono {f g : ι → ℝ} (i : ι) (h : ∀ k, π k = π i → f k ≤ g k) :
    cellMean π f i ≤ cellMean π g i :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k hk => h k ((mem_cell π).mp hk)))
    (cell_card_pos π i).le

theorem cellMean_sq (f : ι → ℝ) (i : ι) :
    cellMean π f i ^ 2 ≤ cellMean π (fun j => f j ^ 2) i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (cell π (π i)) f (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  have hp := cell_card_pos π i
  rw [cellMean, cellMean, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).mpr
  exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

theorem cellMean_sum (f : ι → ι → ℝ) (i : ι) :
    (∑ j, cellMean π (fun k => f k j) i) = cellMean π (fun k => ∑ j, f k j) i := by
  unfold cellMean
  rw [← Finset.sum_div, Finset.sum_comm]

theorem rowError_le {C : ι → ι → ℝ} {B : ℝ}
    (h : ∀ i k, π k = π i → (∑ j, (C i j - C k j)^2) ≤ B) (i : ι) :
    (∑ j, rowError π C i j ^ 2) ≤ B := by
  calc
    _ ≤ ∑ j, cellMean π (fun k => (C i j - C k j)^2) i := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he := cellMean_sq π (fun k => C i j - C k j) i
      rw [cellMean_sub, cellMean_const] at he
      exact he
    _ ≤ _ := by
      rw [cellMean_sum π (fun k j => (C i j - C k j)^2)]
      exact (cellMean_mono π (g := fun _ => B) i (h i)).trans_eq (cellMean_const π B i)

variable (p : Ω → ℝ) (X : ι → Ω → ℝ) {v : ι → E} {a : ℝ}

theorem rowError_eq (i j : ι) :
    rowError π (pairKernel p X) i j = ∑ σ, p σ * (X i σ - smooth π X i σ) * X j σ := by
  simp only [rowError, pairKernel, smooth, cellMean, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, Finset.mul_sum,
    ← mul_div_assoc, div_mul_eq_mul_div]
  rw [Finset.sum_comm (s := cell π (π i))]

omit [Fintype Ω] in
private theorem discarded_inner (hv : Signal.Orthogonal v) (ha : ∀ i, ‖v i‖ = a)
    (σ τ : Ω) :
    ⟪Signal.linear v X σ, Signal.linear v X τ⟫ -
      ⟪Signal.linear v (smooth π X) σ, Signal.linear v (smooth π X) τ⟫ =
      a^2 * ∑ i, X i σ * (X i τ - smooth π X i τ) := by
  rw [← smooth_projects X hv ha π σ τ, hv.inner_linear_linear, hv.inner_linear_linear]
  simp only [ha, mul_assoc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Exact transpose contraction identity for the overlap variance. -/
theorem discarded_overlap (hv : Signal.Orthogonal v) (ha : ∀ i, ‖v i‖ = a) :
    overlapError p (Signal.linear v X) (Signal.linear v (smooth π X)) =
      a ^ 4 * ∑ i, ∑ j, rowError π (pairKernel p X) i j * rowError π (pairKernel p X) j i := by
  let F (i : ι) (σ τ : Ω) := X i σ * (X i τ - smooth π X i τ)
  let H (σ τ : Ω) :=
    ⟪Signal.linear v X σ, Signal.linear v X τ⟫ -
      ⟪Signal.linear v (smooth π X) σ, Signal.linear v (smooth π X) τ⟫
  have he (σ τ : Ω) :
      H σ τ ^ 2 = ∑ i, ∑ j, a^4 * (F i τ σ * F j σ τ) := by
    have hs : H σ τ = H τ σ := by
      unfold H
      rw [real_inner_comm (Signal.linear _ _ σ), real_inner_comm (Signal.linear _ _ σ)]
    rw [sq, hs]
    conv_lhs => rhs; rw [← hs]
    unfold H
    rw [discarded_inner π X hv ha, discarded_inner π X hv ha, mul_mul_mul_comm,
      Finset.sum_mul_sum]
    simp only [← Finset.mul_sum, F]
    ring
  unfold overlapError
  change (∑ σ, ∑ τ, p σ * p τ * H σ τ ^ 2) = _
  simp only [he, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext σ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext σ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowError_eq, rowError_eq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, F]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

theorem discarded_overlap_le (hv : Signal.Orthogonal v) (ha : ∀ i, ‖v i‖ = a)
    {B : ℝ} (h : ∀ i k, π k = π i →
      (∑ j, (pairKernel p X i j - pairKernel p X k j)^2) ≤ B) :
    overlapError p (Signal.linear v X) (Signal.linear v (smooth π X)) ≤
      a^4 * (Fintype.card ι : ℝ) * B := by
  let C := rowError π (pairKernel p X)
  have hs : (∑ i, ∑ j, C i j ^ 2) ≤ (Fintype.card ι : ℝ) * B := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => rowError_le π h i)).trans_eq ?_
    simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : ι × ι => C z.1 z.2) (fun z => C z.2 z.1)
  simp only [Fintype.sum_prod_type] at hcs
  rw [Finset.sum_comm (f := fun i j => C j i ^ 2)] at hcs
  rw [discarded_overlap π p X hv ha, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_of_sq_le_sq (hcs.trans_eq (sq _).symm)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hs

end UniqueCFT.Sharp

end
