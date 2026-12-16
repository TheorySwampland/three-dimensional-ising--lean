module

public import UniqueCFT.Lattice.Report.Arc.Erase
public import UniqueCFT.Lattice.Report.Null.Resampling.Physical

/-! The large fine expectation of the unreported interior is unchanged
by the smaller fine-box conditional operator. The identity is exact
before the outer box is sent to infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

def hidden (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (B : Null.Base A) (k : ℕ)
    (f : (Site → Y) → A) (x : Site → Y) :=
  ∑ z, Resampling.mass B w a q k x z * f (overwrite (box k) x z)

theorem hide_outer (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (f : (Site → Y) → A) :
    (∑ z, Resampling.mass B w a q (size n j) e z *
      (outer T j m x (overwrite (box (size n j)) e z) *
        hidden w a q B (n*m) f (overwrite (box (size n j)) e z))) =
    ∑ z, Resampling.mass B w a q (size n j) e z *
      (outer T j m x (overwrite (box (size n j)) e z) *
        f (overwrite (box (size n j)) e z)) := by
  have hs : n*m ≤ size n j := (Nat.mul_le_mul_left n hm).trans (Nat.le_add_right _ _)
  refine Eq.trans ?_ (Resampling.balance B w a q hc hs e (fun y => outer T j m x y * f y))
  refine Finset.sum_congr rfl fun z _ => congrArg (Resampling.mass B w a q (size n j) e z * ·) ?_
  rw [hidden,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [outer_invariant T ho,mul_left_comm]

theorem erase_identity (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (f : (Site → Y) → A) :
    (∑ v : Word Y m, partition w a q T j (overwrite (box m) x v) e *
      expect w a q T j (overwrite (box m) x v) e f) =
    ∑ v : Word Y m, partition w a q T j (overwrite (box m) x v) e *
      expect w a q T j (overwrite (box m) x v) e (hidden w a q B (n*m) f) := by
  rw [erase_report w a q T hm,erase_report w a q T hm,hide_outer w a q T hc ho hm]

theorem hidden_eval [FiniteDimensional ℝ A] (B : Null.Base A) (k : ℕ)
    (f : A ⊗[ℝ] ↥(localized Y)) :
    hidden w a q B k (fun y => eval y f) = fun y => eval y (Resampling.project B w a q k f) :=
  funext fun y => (Resampling.project_apply B w a q k f y).symm

end UniqueCFT.Report.Arc.Posterior
end
