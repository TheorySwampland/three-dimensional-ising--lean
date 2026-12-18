module

public import StressTensor.Separation.Pairing
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-! Exact orbit combinatorics at a double insertion. Only the symmetry
of the magnetic labels is used, and any number of spectators is allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation

variable {E : MatrixElement} {a b : Fin 4}

/-- Insert a list before the unspecified remaining labels. -/
def read (E : MatrixElement) : Pairing → MatrixElement
  | [] => E
  | (a, x, y) :: p => read (C E a x y) p

@[simp] theorem read_nil (E : MatrixElement) : read E [] = E := rfl

theorem read_cons (E : MatrixElement) (a : Fin 4) (x y : Point 2) (p : Pairing) :
    read E ((a, x, y) :: p) = read (C E a x y) p := rfl

theorem read_append (E : MatrixElement) (p q : Pairing) :
    read E (p ++ q) = read (read E p) q := by
  induction p generalizing E with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨a,x,y⟩ := e
    exact ih (C E a x y)

theorem read_matrix (E : MatrixElement) (p : Pairing) : read E p [] = matrix E p := by
  induction p generalizing E with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨a,x,y⟩ := e
    exact ih (C E a x y)

theorem matrix_append (E : MatrixElement) (p q : Pairing) :
    matrix E (p ++ q) = matrix (read E p) q := by
  rw [← read_matrix, read_append, read_matrix]

theorem Symmetric.insert (he : Symmetric E) (a : Fin 4) (x y : Point 2) :
    Symmetric (C E a x y) := by
  intro u v huv
  exact Finset.sum_congr rfl fun _ _ => he ((huv.cons _).cons _)

theorem Symmetric.read_word (he : Symmetric E) (p : Pairing) : Symmetric (read E p) := by
  induction p generalizing E with
  | nil => exact he
  | cons e p ih =>
    obtain ⟨a,x,y⟩ := e
    exact ih (he.insert a x y)

theorem Symmetric.commute (he : Symmetric E) (a b : Fin 4) (u v x y : Point 2) :
    C (C E a u v) b x y = C (C E b x y) a u v := by
  funext w
  unfold C
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => he ?_
  exact (List.perm_append_comm (l₁ := [act g u, act (op g a) v])
    (l₂ := [act h x, act (op h b) y])).append_right w

theorem Symmetric.perm (he : Symmetric E) {p q : Pairing} (h : p.Perm q) :
    read E p = read E q := by
  induction h generalizing E with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨a,x,y⟩ := e
    exact ih (he.insert a x y)
  | swap e f l =>
    obtain ⟨a,u,v⟩ := e
    obtain ⟨b,x,y⟩ := f
    rw [read_cons, read_cons, he.commute b a x y u v, read_cons, read_cons]
  | trans _ _ hp hq => exact (hp he).trans (hq he)

theorem Symmetric.matrix_perm (he : Symmetric E) {p q : Pairing} (h : p.Perm q) :
    matrix E p = matrix E q := by rw [← read_matrix, he.perm h, read_matrix]

theorem Symmetric.swap_end (he : Symmetric E) (a : Fin 4) (x y : Point 2) :
    C E a x y = C E a y x := by
  funext w
  refine Fintype.sum_equiv (shift a) _ _ fun g => ?_
  simp only [shift_apply, op_cancel]
  exact he (List.Perm.swap _ _ _)

private theorem split_group (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (g : Fin 4)
    (F : Fin 4 → ℝ) :
    ∑ h, F h = F g + F (op g b) + (F (op g a) + F (op (op g a) b)) := by
  let f := ![g, op g b, op g a, op (op g a) b]
  have hi : Function.Bijective f := by
    have H : ∀ (a b g : Fin 4), a ≠ 0 → b ≠ 0 → a ≠ b →
        Function.Injective ![g, op g b, op g a, op (op g a) b] := by
      decide
    exact (Finite.injective_iff_bijective).mp (H a b g ha hb hab)
  rw [← Equiv.sum_comp (Equiv.ofBijective f hi) F]
  simp [f, Fin.sum_univ_succ, add_assoc]

/-- The first and second arguments are the colliding and the remote
point, respectively. The first argument alone has a singularity at z. -/
def U (E : MatrixElement) (a b : Fin 4) (z u v : Point 2) : ℝ :=
  ∑ g : Fin 4, E [act g u, act g z, act (op g a) v, act (op g b) z]

theorem orbit_pair (he : Symmetric E) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z x y : Point 2) :
    C (B E b z) a x y [] = 2 * (U E a b z x y + U E a b z y x) := by
  rw [show B E b z = C E b z z from rfl, ← he.commute]
  -- Place the first pair outside the sum over the four positions of b.
  simp only [C, U]
  rw [Finset.sum_comm]
  let F (x y : Point 2) (g : Fin 4) :=
    E [act g x, act g z, act (op g a) y, act (op g b) z]
  change _ = 2 * ((∑ g, F x y g) + ∑ g, F y x g)
  rw [← Equiv.sum_comp (shift a) (F y x), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [split_group ha hb hab g]
  simp only [F, shift_apply, op_cancel]
  have h₁ (A B D G : Point 2) : E [A,B,D,G] = E [A,D,B,G] :=
    he ((List.Perm.swap _ _ _).cons _)
  have h₂ (A B D G : Point 2) : E [A,B,G,D] = E [A,B,D,G] :=
    he (((List.Perm.swap _ _ _).cons _).cons _)
  have h₃ (A B D G : Point 2) : E [A,B,D,G] = E [B,A,D,G] :=
    he (List.Perm.swap _ _ _)
  rw [h₂ _ _ (act g z), h₂ _ _ (act (op g a) z),
    h₁ _ _ (act g z), h₃ _ _ (act (op g a) z), h₁ _ _ (act (op g a) z)]
  ring

theorem orbit_diagonal (he : Symmetric E) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z x : Point 2) : B (B E b z) a x [] = 4 * U E a b z x x := by
  change C (B E b z) a x x [] = _
  rw [orbit_pair he ha hb hab]
  ring

end StressTensor.Separation
end
