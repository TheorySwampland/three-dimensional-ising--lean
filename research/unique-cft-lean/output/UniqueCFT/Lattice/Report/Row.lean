module

public import UniqueCFT.Lattice.Report.Energy
import Mathlib.Tactic.Ring

/-! The density increment seen by one old label. The row is computed
from joint probabilities of successive labels at the two ends. Its
hidden-variable expression is used only in the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {X Y A B U V : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V]

theorem Law.posterior_joint (p : Law X) (T : X → Law A) (f : X → A → ℝ) :
    (p.bind T).mean (fun a => (p.posterior T a).mean (fun x => f x a)) =
      p.mean (fun x => (T x).mean (f x)) := by
  rw [Law.mean, Law.mean]
  simp_rw [p.posterior_mean, Law.mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Independent readings of two distinct input records. -/
def separate (T : X → Law A) (S : Y → Law B) (z : X × Y) : Law (A × B) :=
  (T z.1).pair (S z.2)

/-- The row can be computed entirely from two adjacent finite tables. -/
def row (M : Law (A × U)) (N : Law (B × V)) (K : A × B → ℝ) (K' : U × V → ℝ)
    (a : A) : ℝ :=
  ∑ u, M.mass (a, u) * N.mean (fun z => (K' (u, z.2) - K (a, z.1)) ^ 2)

theorem row_nonneg (M : Law (A × U)) (N : Law (B × V)) (K : A × B → ℝ)
    (K' : U × V → ℝ) (a : A) : 0 ≤ row M N K K' a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Law.positive _ _).le
    (N.mean_nonneg fun _ => sq_nonneg _)

variable (p : Law X) (q : Law Y) (T : X → Law A) (S : Y → Law B)
  (T' : X → Law U) (S' : Y → Law V) (K : A × B → ℝ) (K' : U × V → ℝ)

/-- The conditional average inside a row, before summation over x and y. -/
def rowSquare (S : Y → Law B) (T' : X → Law U) (S' : Y → Law V)
    (K : A × B → ℝ) (K' : U × V → ℝ) (a : A) (z : X × Y) : ℝ :=
  ((S z.2).pair (separate T' S' z)).mean
    (fun w => (K' w.2 - K (a, w.1)) ^ 2)

theorem row_eq (a : A) :
    row (p.joint T T') (q.joint S S') K K' a =
      (p.bind T).mass a * ((p.posterior T a).pair q).mean (rowSquare S T' S' K K' a) := by
  let f := fun u => (q.joint S S').mean (fun z => (K' (u, z.2) - K (a, z.1)) ^ 2)
  have hmass (u) :
      (p.joint T T').mass (a, u) = (p.bind T).mass a * ((p.posterior T a).bind T').mass u :=
    (p.posterior_mean T a (fun x => (T' x).mass u)).symm
  have hrow : row (p.joint T T') (q.joint S S') K K' a =
      (p.bind T).mass a * ((p.posterior T a).bind T').mean f := by
    simp only [row, hmass, Law.mean, f, Finset.mul_sum, mul_assoc]
  rw [hrow, Law.bind_mean, Law.pair_mean]
  apply congrArg ((p.bind T).mass a * ·)
  apply congrArg (p.posterior T a).mean
  funext x
  simp only [f, Law.joint, Law.bind_mean, Law.pair_mean, rowSquare, separate]
  rw [(T' x).mean_comm q]
  apply congrArg q.mean
  funext y
  rw [(T' x).mean_comm (S y)]

/-- Summing the computable rows gives the squared density increment. -/
theorem sum_row :
    ∑ a, row (p.joint T T') (q.joint S S') K K' a =
      (p.pair q).increment (separate T S) (separate T' S') K K' := by
  simp_rw [row_eq p q T S T' S' K K']
  let f := fun x a => q.mean (fun y => rowSquare S T' S' K K' a (x, y))
  change (p.bind T).mean (fun a => ((p.posterior T a).pair q).mean
    (rowSquare S T' S' K K' a)) = _
  simp_rw [Law.pair_mean]
  rw [p.posterior_joint T f]
  simp only [f, Law.increment, Law.joint, Law.bind_mean, Law.pair_mean, separate, rowSquare]
  apply congrArg p.mean
  funext x
  rw [(T x).mean_comm q]

end UniqueCFT.Report
end
