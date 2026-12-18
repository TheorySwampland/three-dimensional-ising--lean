module

public import StressTensor.ParityBridge.Basic
public import StressTensor.Cone.Test
public import StressTensor.Separation.Collision

/-! Fourier expansion by successive insertion of individual folded readings.
A same-color pair belongs to the span of the four orbit pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open QFTInfra.Foundation StressTensor.Cone StressTensor.Separation

abbrev Letter := Fin 4 × Point 2

def insert (E : MatrixElement) (c : Fin 4) (x : Point 2) : MatrixElement :=
  fun w => ∑ g, weight c g * E (act g x :: w)

def fold (E : MatrixElement) : List Letter → ℝ
  | [] => E []
  | (c, x) :: w => fold (insert E c x) w

variable {E : MatrixElement}

theorem symmetric_insert (he : Separation.Symmetric E) (c : Fin 4) (x : Point 2) :
    Separation.Symmetric (insert E c x) := by
  intro u v huv
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (he (huv.cons _))

theorem insert_commute (he : Separation.Symmetric E) (c d : Fin 4) (x y : Point 2) :
    insert (insert E c x) d y = insert (insert E d y) c x := by
  funext w
  simp only [insert, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [he (List.Perm.swap _ _ _), mul_left_comm]

theorem fold_perm (he : Separation.Symmetric E) {l w : List Letter} (hp : l.Perm w) :
    fold E l = fold E w := by
  induction hp generalizing E with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨c,x⟩ := e
    exact ih (symmetric_insert he c x)
  | swap e d l =>
    obtain ⟨c,x⟩ := e
    obtain ⟨b,y⟩ := d
    simp only [fold, insert_commute he c b x y]
  | trans _ _ hu hv => exact (hu he).trans (hv he)

theorem fold_linear (l : List Letter) (s : Fin 4 → ℝ) (F : Fin 4 → MatrixElement) :
    fold (fun w => ∑ a, s a * F a w) l = ∑ a, s a * fold (F a) l := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c,x⟩ := e
    have h : insert (fun w => ∑ a, s a * F a w) c x =
        (fun w => ∑ a, s a * insert (F a) c x w) := by
      funext w
      simp only [insert, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [fold, h]
    exact ih (fun a => insert (F a) c x)

theorem weight_pair (c g a : Fin 4) :
    weight c g * weight c (op g a) = weight c 0 * weight c a := by
  fin_cases c <;> fin_cases g <;> fin_cases a <;> norm_num [weight, op]

theorem insert_pair (E : MatrixElement) (c : Fin 4) (x y : Point 2) :
    insert (insert E c x) c y =
    (fun w => ∑ a, weight c 0 * weight c a * C E a x y w) := by
  funext w
  simp only [insert, C, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a g =>
    weight c 0 * weight c a * E (act g x :: act (op g a) y :: w))]
  refine Finset.sum_congr rfl fun g _ => ?_
  symm
  refine Fintype.sum_equiv (Separation.shift g) _ _ fun a => ?_
  rw [shift_apply, op_comm a g, ← weight_pair c g a, mul_assoc, mul_left_comm]

theorem fold_pair (E : MatrixElement) (c : Fin 4) (x y : Point 2) (l : List Letter) :
    fold E ((c,x) :: (c,y) :: l) = ∑ a, weight c 0 * weight c a * fold (C E a x y) l := by
  rw [fold, fold, insert_pair]
  exact fold_linear l (fun a => weight c 0 * weight c a) (fun a => C E a x y)

theorem fold_ofFn (E : MatrixElement) {n : ℕ} (c : Fin n → Fin 4) (x : Config 2 n) :
    fold E (List.ofFn (fun i => (c i, x i))) = ∑ g : Fin n → Fin 4,
      (∏ i, weight (c i) (g i)) * E (List.ofFn (fun i => act (g i) (x i))) := by
  induction n generalizing E with
  | zero => simp [fold]
  | succ n ih =>
    let F := fun g : Fin (n + 1) → Fin 4 =>
      (∏ i, weight (c i) (g i)) * E (List.ofFn (fun i => act (g i) (x i)))
    rw [List.ofFn_succ, fold, ih (insert E (c 0) (x 0)) (fun i => c i.succ) (fun i => x i.succ)]
    change _ = ∑ g, F g
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 4)).sum_comp F,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [insert, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [F, Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]
    ring

end StressTensor.ParityBridge
end
