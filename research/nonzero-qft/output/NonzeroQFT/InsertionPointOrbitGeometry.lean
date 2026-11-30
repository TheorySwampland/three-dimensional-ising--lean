module

public import NonzeroQFT.RegularityNativeMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The positive centers for a finite midpoint insertion orbit. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom

/-- A row of `N` midpoint insertions followed by the endpoint configuration
translated forward by `N * t`. -/
def insertionPointCenters (i : Fin 3) (t : ℝ) (N : ℕ) {k : ℕ}
    (x : Config 2 k) : Config 2 (N + k) :=
  let v : Point 2 := Pi.single i 1
  Fin.append (fun j => (t / 2) • v + ((j : ℝ) * t) • v)
    (fun j => x j + ((N : ℝ) * t) • v)

@[simp] theorem insertionPointCenters_castAdd (i : Fin 3) (t : ℝ) (N : ℕ) {k : ℕ}
    (x : Config 2 k) (j : Fin N) :
    insertionPointCenters i t N x (Fin.castAdd k j) =
      (t / 2) • (Pi.single i 1 : Point 2) + ((j : ℝ) * t) • (Pi.single i 1 : Point 2) := by
  simp [insertionPointCenters]

@[simp] theorem insertionPointCenters_natAdd (i : Fin 3) (t : ℝ) (N : ℕ) {k : ℕ}
    (x : Config 2 k) (j : Fin k) :
    insertionPointCenters i t N x (Fin.natAdd N j) =
      x j + ((N : ℝ) * t) • (Pi.single i 1 : Point 2) := by
  simp [insertionPointCenters]

theorem insertionPointCenters_pos (i : Fin 3) {t : ℝ} (ht : 0 < t) (N : ℕ) {k : ℕ}
    {x : Config 2 k} (hpos : ∀ j, 0 < x j i) (j : Fin (N + k)) :
    0 < insertionPointCenters i t N x j i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simpa only [insertionPointCenters_castAdd, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] using
      add_pos_of_pos_of_nonneg (half_pos ht) (mul_nonneg (Nat.cast_nonneg a.val) ht.le)
  · simpa only [insertionPointCenters_natAdd, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] using
      add_pos_of_pos_of_nonneg (hpos a) (mul_nonneg (Nat.cast_nonneg N) ht.le)

/-- The distinct midpoint centers occur strictly before all translated endpoints. -/
theorem insertionPointCenters_injective (i : Fin 3) {t : ℝ} (ht : 0 < t) (N : ℕ)
    {k : ℕ} {x : Config 2 k} (hx : Function.Injective x) (hpos : ∀ j, 0 < x j i) :
    Function.Injective (insertionPointCenters i t N x) := by
  unfold insertionPointCenters
  apply Fin.append_injective_iff.mpr
  refine ⟨?_, fun _ _ h => hx (add_right_cancel h), ?_⟩
  · intro a b h
    have heq := congrArg (fun p : Point 2 => p i) h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at heq
    have hcast : (a : ℝ) = (b : ℝ) :=
      (mul_left_inj' ht.ne').mp (add_left_cancel heq)
    exact Fin.ext (by exact_mod_cast hcast)
  · intro a b h
    have heq := congrArg (fun p : Point 2 => p i) h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at heq
    have ha : (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt a.isLt)
    have hrow := mul_le_mul_of_nonneg_right ha ht.le
    nlinarith only [heq, hrow, ht, hpos b]

/-- A reflected insertion row and an independent positive insertion row occupy
opposite half-spaces. -/
theorem insertionPointCenters_injective_reflected_append_mixed (i : Fin 3) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (N P : ℕ) {k l : ℕ} {x : Config 2 k} {y : Config 2 l}
    (hx : Function.Injective x) (hpos : ∀ j, 0 < x j i)
    (hy : Function.Injective y) (hq : ∀ j, 0 < y j i) :
    Function.Injective (Fin.append
      (fun j => (coordinateFieldMirror i).reflect.symm (insertionPointCenters i t N x j))
      (insertionPointCenters i s P y)) := by
  let m := coordinateFieldMirror i
  refine Fin.append_injective_iff.mpr
    ⟨m.reflect.symm.injective.comp (insertionPointCenters_injective i ht N hx hpos),
      insertionPointCenters_injective i hs P hy hq, fun a b h => ?_⟩
  have heq := congrArg (fun p : Point 2 => p i) (congrArg m.reflect h)
  change m.reflect (m.reflect.symm (insertionPointCenters i t N x a)) i =
    (coordinateFieldMirror i).reflect (insertionPointCenters i s P y b) i at heq
  rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFieldMirror_reflect_apply,
    ite_eq_left rfl] at heq
  linarith only [heq, insertionPointCenters_pos i ht N hpos a,
    insertionPointCenters_pos i hs P hq b]

theorem insertionPointCenters_injective_reflected_append (i : Fin 3) {t : ℝ} (ht : 0 < t)
    (N : ℕ) {k : ℕ} {x : Config 2 k} (hx : Function.Injective x) (hpos : ∀ j, 0 < x j i) :
    Function.Injective (Fin.append
      (fun j => (coordinateFieldMirror i).reflect.symm (insertionPointCenters i t N x j))
      (insertionPointCenters i t N x)) :=
  insertionPointCenters_injective_reflected_append_mixed i ht ht N N hx hpos hx hpos

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
