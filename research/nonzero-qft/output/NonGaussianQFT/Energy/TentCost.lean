module

public import NonGaussianQFT.Energy.Tent
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Volume and Dirichlet energy bounds for the discrete tents. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The inner cube has at least `r ^ 3` sites, each with tent value at least `1/8`. -/
theorem dot_tent_lower (r : ℕ) (hr : 0 < r) :
    (r : ℝ) ^ 3 / 64 ≤ dot (tent r) (tent r) := by
  have hsub : box (r / 2) ⊆ (tent r).support := by
    intro x hx
    exact Finsupp.mem_support_iff.mpr (lt_of_lt_of_le (by norm_num) (tent_ge_on_box_half hr hx)).ne'
  have hcard : (r : ℝ) ^ 3 ≤ ((box (r / 2)).card : ℝ) := by
    rw [box_card_cast]
    gcongr
    exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
  rw [dot_eq]
  calc
    _ ≤ ((box (r / 2)).card : ℝ) / 64 := by gcongr
    _ = ∑ _x ∈ box (r / 2), ((1 : ℝ) / 8) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ x ∈ box (r / 2), tent r x * tent r x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [← pow_two]
      exact pow_le_pow_left₀ (by norm_num) (tent_ge_on_box_half hr hx) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_self_nonneg _

private theorem dot_le_of_support_box {k : ℕ} (hk : 0 < k) {u : Profile} {M : ℝ}
    (hs : u.support ⊆ box k) (hu : ∀ x, |u x| ≤ M) :
    dot u u ≤ 27 * (k : ℝ) ^ 3 * M ^ 2 := by
  have hcard : (u.support.card : ℝ) ≤ 27 * (k : ℝ) ^ 3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
    rw [box_card_cast, show (27 : ℝ) = 3 ^ 3 by norm_num, ← mul_pow]
    gcongr
    have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [dot_eq]
  calc
    _ ≤ ∑ _x ∈ u.support, M ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← pow_two]
      exact sq_le_sq.mpr ((hu x).trans (le_abs_self _))
    _ = (u.support.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- A lattice tent is at most one on its support. -/
theorem dot_tent_le (r : ℕ) (hr : 0 < r) : dot (tent r) (tent r) ≤ 27 * (r : ℝ) ^ 3 := by
  have h (x : Site) : |tent r x| ≤ 1 := by
    rw [abs_of_nonneg (tent_nonneg _ _)]
    exact tent_le_one _ _
  simpa only [one_pow, mul_one] using dot_le_of_support_box hr (support_tent_subset r) h

/-- A single lattice step changes just one of the three factors. -/
theorem abs_tent_step_le {k : ℕ} (hk : 0 < k) (i : Fin 3) (x : Site) :
    |tent k (x - Pi.single i 1) - tent k x| ≤ 1 / (k : ℝ) := by
  have hprod : (∏ j ∈ Finset.univ.erase i, hat k ((x - Pi.single i 1 : Site) j)) =
      ∏ j ∈ Finset.univ.erase i, hat k (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [tent_apply, tent_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    hprod, ← sub_mul, abs_mul]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) ?_
  · rw [Finset.abs_prod]
    simp only [abs_of_nonneg (hat_nonneg _ _)]
    exact Finset.prod_le_one₀ (fun _ _ => hat_nonneg _ _) (fun _ _ => hat_le_one _ _)
  · rw [Pi.sub_apply, Pi.single_eq_same, abs_sub_comm]
    simpa using abs_hat_sub_le hk (x i) (x i - 1)

/-- The hat vanishes on the outer faces, so the one-step differences stay
inside the same closed cube. -/
private theorem support_tent_step_subset (k : ℕ) (i : Fin 3) :
    (shift (Pi.single i 1) (tent k) - tent k).support ⊆ box k := by
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hs | hs
  · rw [Finsupp.mem_support_iff, shift_apply] at hs
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have hlt := natAbs_lt_of_tent_ne_zero hs j
    by_cases hj : j = i
    · subst j
      rw [Pi.sub_apply, Pi.single_eq_same] at hlt
      omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero] at hlt
      omega
  · exact support_tent_subset k hs

/-- The discrete Dirichlet energy grows at most linearly in the radius. -/
theorem gradientSq_tent_le (k : ℕ) (hk : 0 < k) : gradientSq (tent k) ≤ 81 * (k : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin 3, 27 * (k : ℝ) := by
      unfold gradientSq
      refine Finset.sum_le_sum fun i _ => ?_
      have h (x : Site) : |(shift (Pi.single i 1) (tent k) - tent k) x| ≤ 1 / (k : ℝ) := by
        rw [Finsupp.sub_apply, shift_apply]
        exact abs_tent_step_le hk i x
      refine (dot_le_of_support_box hk (support_tent_step_subset k i) h).trans_eq ?_
      field_simp
    _ = _ := by simp; ring

/-- Cost at an arbitrary comparison scale, uniform in both radii. -/
theorem cost_tent_le (k r : ℕ) (hk : 0 < k) :
    cost r (tent k) ≤ 81 * ((k : ℝ) ^ 3 + (r : ℝ) ^ 2 * k) := by
  unfold cost
  refine (add_le_add (dot_tent_le k hk)
    (mul_le_mul_of_nonneg_left (gradientSq_tent_le k hk) (sq_nonneg (r : ℝ)))).trans ?_
  linarith [show 0 ≤ (k : ℝ) ^ 3 by positivity]

theorem exists_cost_tent_le : ∃ C : ℝ, 0 < C ∧ ∀ k r : ℕ, 0 < k → 0 < r →
    cost r (tent k) ≤ C * ((k : ℝ) ^ 3 + (r : ℝ) ^ 2 * k) :=
  ⟨81, by norm_num, fun k r hk _ => cost_tent_le k r hk⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
