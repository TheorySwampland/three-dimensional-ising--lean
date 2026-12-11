module

public import NonGaussianQFT.Energy.Basic

/-! Compactly supported piecewise linear test profiles on the lattice. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The unit hat on the integer line, with the zero profile at radius zero. -/
def hat (r : ℕ) (x : ℤ) : ℝ :=
  if r = 0 then 0 else max 0 (1 - (x.natAbs : ℝ) / r)

theorem hat_nonneg (r : ℕ) (x : ℤ) : 0 ≤ hat r x := by
  unfold hat
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem hat_le_one (r : ℕ) (x : ℤ) : hat r x ≤ 1 := by
  unfold hat
  split
  · exact zero_le_one
  · exact max_le zero_le_one (sub_le_self _ (by positivity))

@[simp] theorem hat_neg (r : ℕ) (x : ℤ) : hat r (-x) = hat r x := by simp [hat]

theorem hat_zero {r : ℕ} (hr : 0 < r) : hat r 0 = 1 := by simp [hat, hr.ne']

theorem hat_eq_zero_of_le_natAbs {r : ℕ} {x : ℤ} (h : r ≤ x.natAbs) : hat r x = 0 := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simp [hat]
  rw [hat, ite_eq_right hr.ne', max_eq_left]
  exact sub_nonpos.mpr ((one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr h))

theorem hat_eq_of_natAbs_le {r : ℕ} (hr : 0 < r) {x : ℤ} (h : x.natAbs ≤ r) :
    hat r x = 1 - (x.natAbs : ℝ) / r := by
  rw [hat, ite_eq_right hr.ne', max_eq_right]
  exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr h))

theorem abs_hat_sub_le {r : ℕ} (hr : 0 < r) (x y : ℤ) :
    |hat r x - hat r y| ≤ ((x - y).natAbs : ℝ) / r := by
  simp only [hat, ite_eq_right hr.ne', Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) (Nat.cast_nonneg _)

private theorem natAbs_lt_of_prod_hat_ne_zero {r : ℕ} {x : Site}
    (h : (∏ i : Fin 3, hat r (x i)) ≠ 0) (i : Fin 3) : (x i).natAbs < r := by
  have hi := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  exact lt_of_not_ge fun h => hi (hat_eq_zero_of_le_natAbs h)

/-- The tensor product of three hats, as a finitely supported lattice profile. -/
def tent (r : ℕ) : Profile :=
  Finsupp.onFinset (box r) (fun x => ∏ i : Fin 3, hat r (x i)) fun x h => by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hlt := natAbs_lt_of_prod_hat_ne_zero h i
    omega

theorem tent_apply (r : ℕ) (x : Site) : tent r x = ∏ i : Fin 3, hat r (x i) := rfl

theorem natAbs_lt_of_tent_ne_zero {r : ℕ} {x : Site} (h : tent r x ≠ 0) (i : Fin 3) :
    (x i).natAbs < r := natAbs_lt_of_prod_hat_ne_zero h i

theorem support_tent_subset (r : ℕ) : (tent r).support ⊆ box r :=
  Finsupp.support_onFinset_subset

theorem tent_nonneg (r : ℕ) (x : Site) : 0 ≤ tent r x := by
  rw [tent_apply]
  exact Finset.prod_nonneg fun _ _ => hat_nonneg _ _

theorem tent_le_one (r : ℕ) (x : Site) : tent r x ≤ 1 := by
  rw [tent_apply]
  exact Finset.prod_le_one₀ (fun _ _ => hat_nonneg _ _) (fun _ _ => hat_le_one _ _)

theorem tent_zero {r : ℕ} (hr : 0 < r) : tent r 0 = 1 := by simp [tent_apply, hat_zero hr]

@[simp] theorem mirror_tent (i : Fin 3) (r : ℕ) : mirror i (tent r) = tent r := by
  ext x
  rw [mirror_apply, tent_apply, tent_apply, reflectSite_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj]

/-- Each factor in the inner cube is at least one half. -/
theorem tent_ge_on_box_half {r : ℕ} (hr : 0 < r) {x : Site} (hx : x ∈ box (r / 2)) :
    (1 : ℝ) / 8 ≤ tent r x := by
  calc
    _ = ∏ _i : Fin 3, ((1 : ℝ) / 2) := by norm_num
    _ ≤ _ := by
      rw [tent_apply]
      refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => ?_
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
      have hh : 2 * (x i).natAbs ≤ r := by omega
      rw [hat_eq_of_natAbs_le hr (by omega)]
      have hd : ((x i).natAbs : ℝ) / r ≤ 1 / 2 := by
        apply (div_le_div_iff₀ (Nat.cast_pos.mpr hr) (by norm_num : (0 : ℝ) < 2)).mpr
        rw [one_mul, mul_comm]
        exact_mod_cast hh
      linarith

private theorem abs_prod_hat_sub_le (r : ℕ) (x y : Site) (s : Finset (Fin 3)) :
    |(∏ i ∈ s, hat r (x i)) - ∏ i ∈ s, hat r (y i)| ≤
      ∑ i ∈ s, |hat r (x i) - hat r (y i)| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    refine (abs_sub_le _ (hat r (y i) * ∏ j ∈ s, hat r (x j)) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hat_nonneg _ _)]
    apply add_le_add
    · apply mul_le_of_le_one_right (abs_nonneg _)
      rw [Finset.abs_prod]
      simp only [abs_of_nonneg (hat_nonneg _ _)]
      exact Finset.prod_le_one₀ (fun _ _ => hat_nonneg _ _) (fun _ _ => hat_le_one _ _)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _ _)).trans ih

/-- The lattice Lipschitz bound uses the maximum coordinate distance. -/
theorem abs_tent_sub_le {r : ℕ} (hr : 0 < r) (x y : Site) :
    |tent r x - tent r y| ≤ 3 * (latticeRadius (x - y) : ℝ) / r := by
  rw [tent_apply, tent_apply]
  refine (abs_prod_hat_sub_le r x y Finset.univ).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, (latticeRadius (x - y) : ℝ) / r := by
      refine Finset.sum_le_sum fun i hi => (abs_hat_sub_le hr _ _).trans ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => ((x - y) j).natAbs) hi)
    _ = _ := by simp [mul_div_assoc]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
