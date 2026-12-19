module

public import StressTensor.IsingIII.Conservation.Contact.Flat
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-! # Weighted summation by parts on the periodic lattice -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} [NeZero N] {β : ℝ} {g : Test N} {w : Point N → ℝ}
  {S : Set (Point N)} {J : Fin 3 → Reading}

theorem sum_by_parts (w : Point N → ℝ) (d : Point N) (f : Point N → ℂ) :
    ∑ p, (w p : ℂ) * (f (p+d) - f p) =
      ∑ p, ((w (p-d) : ℂ) - w p) * f p := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
    Equiv.sum_comp (Equiv.addRight d) (fun p : Point N => (w (p-d) : ℂ) * f p)

/-- In a sum of differences we only have to compare the two functions
where the discrete derivative of the velocity is nonzero. -/
theorem replace_difference (w : Point N → ℝ) (d : Point N) (f f' : Point N → ℂ)
    (h : ∀ p, w (p-d) ≠ w p → f p = f' p) :
    ∑ p, (w p : ℂ) * (f (p+d) - f p) = ∑ p, (w p : ℂ) * (f' (p+d) - f' p) := by
  rw [sum_by_parts, sum_by_parts]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases he : w (p-d) = w p
  · rw [he, sub_self, zero_mul, zero_mul]
  rw [h p he]

def differences (A : Fin 3 → Point N → ℂ) (p : Point N) : ℂ :=
  ∑ i, (A i (p + wrap N (axis i)) - A i p)

theorem replace_divergence (w : Point N → ℝ) (A C : Fin 3 → Point N → ℂ)
    (h : ∀ i p, w (p - wrap N (axis i)) ≠ w p → A i p = C i p) :
    ∑ p, (w p : ℂ) * differences A p = ∑ p, (w p : ℂ) * differences C p := by
  simp only [differences, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Point N))]
  exact Finset.sum_congr rfl fun i _ => replace_difference w _ _ _ (h i)

theorem Slice.eval_weighted (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hg : Uses S g) (hf : FlatOn (margin m) S w) :
    (total β (periodicResponse J (factors g) w) : ℂ) =
      ∑ p, (w p : ℂ) * differences (fun i => L.atReading g m (J i)) p := by
  change evaluate β g (fun X => ∑ p, w p * divergence J (sample p X)) = _
  rw [eval_sum _ (fun p X => w p * divergence J (sample p X))]
  let A := fun (i : Fin 3) (p : Point N) => evaluate β g (fun X => J i (sample p X))
  refine Eq.trans ?_ (replace_divergence w A (fun i => L.atReading g m (J i))
    (fun i p he => L.eval_at (by omega) (by unfold length; omega) (hJ i) (hg.avoids hf i he)))
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_scale (w p), eval_divergence]
  rfl

/-- Evaluate the balance law at a single time. The spatial differences
are replaced by a difference between consecutive insertions. -/
theorem Slice.matrix_difference (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J))
    (g : Test N) (t : ZMod N) (a : Site N) :
    differences (fun i => L.atReading g m (J i)) (t, a) =
      L.pair (t - (m : ZMod N) + 1) g (L.insert m (J 0) a) -
        L.pair (t - (m : ZMod N)) g (L.push (L.insert m (J 0) a)) := by
  have he := congrArg (L.pair (t - (m : ZMod N)) g) (L.balance_zero hN hJ hc a)
  simp only [Slice.balance, Slice.pair_add, Slice.pair_sub, Slice.pair_zero] at he
  have he₀ : (t, a) = center m (t - (m : ZMod N)) a := by simp [center]
  have eq (s : ZMod N) (p : Site N) (i : Fin 3) :
      L.atReading g m (J i) (center m s p) = L.pair s g (L.insert m (J i) p) := by
    simp [Slice.atReading, center]
  rw [he₀, differences, Fin.sum_univ_three, center_time, center_first, center_second]
  simp only [eq]
  conv_rhs => rw [← add_zero (L.pair _ _ _ - _), ← he]
  abel

/-- The two time insertions now cancel against each other for each
weighted plane separately. -/
theorem Slice.plane_cancel (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J))
    (hg : Uses S g) (hf : FlatOn (margin m) S w) (t : ZMod N) :
    ∑ a, (w (t, a) : ℂ) * differences (fun i => L.atReading g m (J i)) (t, a) = 0 := by
  have hm := L.pair_move _ g _ (L.charge_comm hN hJ hc hg hf t)
  simp only [Slice.charge, Slice.push_sum, Slice.push_smul, Slice.pair_sum, Slice.pair_smul] at hm
  simp only [L.matrix_difference hN hJ hc, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hm.symm

theorem Slice.product_test (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J))
    (hg : Uses S g) (hf : FlatOn (margin m) S w) :
    total β (periodicResponse J (factors g) w) = 0 := by
  apply Complex.ofReal_injective
  rw [L.eval_weighted hN hJ hg hf, Complex.ofReal_zero, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun t _ => L.plane_cancel hN hJ hc hg hf t

end StressTensor.IsingIII.Conservation.Lattice
