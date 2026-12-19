module

public import StressTensor.IsingIII.Conservation.Contact.Evaluation
public import StressTensor.IsingIII.Conservation.Contact.Periodic
public import StressTensor.IsingIII.Conservation.Boundary.Main
public import StressTensor.IsingIII.Conservation.Separation.Main
import Mathlib.Algebra.BigOperators.Fin

/-! # From contact to a scalar plane charge -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} [NeZero N] {β : ℝ} {J : Fin 3 → Reading}

/-- The local conservation equation as a matrix identity in one layer. -/
def Slice.balance (L : Slice N β) (m : ℕ) (J : Fin 3 → Reading) (a : Site N) : Op (Site N) :=
  (L.push (L.insert m (J 0) a) - L.insert m (J 0) a) +
  (L.insert m (J 1) (a + (1, 0)) - L.insert m (J 1) a) +
  (L.insert m (J 2) (a + (0, 1)) - L.insert m (J 2) a)

theorem Slice.balance_zero (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J)) (a : Site N) :
    L.balance m J a = 0 := by
  have hn : 1 < N := by omega
  have hl : length m + 1 + 2 ≤ N := by unfold length; omega
  apply L.pair_separates 0 hl
  intro g hg
  have h₀ : ∀ j : ℕ, j < length m → g (0+j) = fun _ => 1 :=
    fun j hj => hg j (by omega)
  have h₁ : ∀ j : ℕ, j < length m → g (0+1+j) = fun _ => 1 := by
    intro j hj
    rw [add_right_comm, add_assoc, ← Nat.cast_succ]
    exact hg _ (by omega)
  have he : evaluate β g (fun X => divergence J (sample (center m 0 a) X)) = 0 := by
    have hm := (contact_iff_total (by omega : 2 * (m+2) < N)
      (reads_divergence hJ) (center m 0 a)).mp hc _ (observes_exterior a h₀)
    rw [evaluate, hm, Complex.ofReal_zero]
  have hbase (i : Fin 3) (p : Site N) :
      evaluate β g (fun X => J i (sample (center m 0 p) X)) = L.pair 0 g (L.insert m (J i) p) :=
    (L.pair_insert hn (by omega) (hJ i) (avoids_one h₀)).symm
  have hstep : evaluate β g (fun X => J 0 (sample (center m (0+1) a) X)) =
      L.pair 0 g (L.push (L.insert m (J 0) a)) := by
    rw [L.pair_move]
    · exact (L.pair_insert hn (by omega) (hJ 0) (avoids_one h₁)).symm
    have hu : g 0 = fun _ => 1 := by simpa using hg 0 (by omega)
    rw [hu, layerDiag_one, mul_one, one_mul]
  rw [eval_divergence, Fin.sum_univ_three, center_time, center_first, center_second] at he
  simpa only [Slice.balance, Slice.pair_add, Slice.pair_sub, hstep, hbase] using he

private theorem sum_forward (A : Site N → Op (Site N)) (d : Site N) :
    ∑ a, (A (a+d) - A a) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight d) A

theorem Slice.sum_fixed (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J)) :
    L.push (∑ a, L.insert m (J 0) a) = ∑ a, L.insert m (J 0) a := by
  have hsum : ∑ a, L.balance m J a = 0 :=
    Finset.sum_eq_zero fun a _ => L.balance_zero hN hJ hc a
  unfold Slice.balance at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_forward, sum_forward,
    add_zero, add_zero, Finset.sum_sub_distrib, ← L.push_sum, sub_eq_zero] at hsum
  exact hsum

/-- The entire transverse sum of the time component is a scalar even
though the original conservation law holds only modulo contact terms. -/
theorem Slice.sum_scalar (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J)) :
    ∃ c : ℂ, ∑ a, L.insert m (J 0) a = c • (1 : Op (Site N)) :=
  L.plane_scalar (r := reach m) (by unfold reach length; omega)
    (L.insert_confined (by omega) m (J 0)) (L.sum_fixed hN hJ hc)

end StressTensor.IsingIII.Conservation.Lattice
