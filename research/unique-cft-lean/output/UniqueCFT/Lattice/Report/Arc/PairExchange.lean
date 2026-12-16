module

public import UniqueCFT.Lattice.Report.Arc.Posterior
public import UniqueCFT.Lattice.Report.Arc.OddPanel
public import UniqueCFT.Lattice.Report.Null.Resampling.Cross
import Mathlib.Tactic.Ring

/-! A full box of observed blocks has the same exterior likelihood
when its inner fine word is renewed. Cross multiplication isolates
the inner likelihood without division. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word part renew included)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ} {k : Site}

omit [Fintype Y] in
theorem panel_part (a : Y) (hm : m ≤ j) (z : Word Y (size n j)) (hk : k ∈ box m) :
    panel n m a (part (panel_width n hm) z) k = panel n j a z k := by
  funext i
  have h := (Formula.offset n k i).property
  rw [panel,panel,Update.fill,Update.fill,dite_eq_left (cell_in h hk),
    dite_eq_left (cell_in h (included hm hk))]
  rfl

omit [Fintype Y] in
theorem panel_far (a : Y) (ho : Odd n) (z : Word Y (size n j)) (u : Word Y (size n m))
    (hk : k ∉ box m) : panel n j a (renew z u) k = panel n j a z k := by
  funext i
  have h := cell_out ho (Formula.offset n k i).property hk
  rw [panel,panel,Update.fill,Update.fill]
  split
  · rw [renew,dite_eq_right h]
  rfl

theorem likelihood_part (a : Y) (T : Reading B n Y) (hm : m ≤ j)
    (x : Site → Y) (z : Word Y (size n j)) :
    likelihood a T j x z =
      (∏ k ∈ box j \ box m, T.value (panel n j a z k) (x k)) *
      likelihood a T m x (part (panel_width n hm) z) := by
  rw [likelihood,likelihood,←Finset.prod_sdiff (included hm)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by rw [panel_part a hm z hk])

theorem likelihood_cross (a : Y) (T : Reading B n Y) (ho : Odd n) (hm : m ≤ j)
    (x : Site → Y) (z : Word Y (size n j)) (u : Word Y (size n m)) :
    likelihood a T j x z * likelihood a T m x u =
      likelihood a T j x (renew z u) * likelihood a T m x (part (panel_width n hm) z) := by
  have he : (∏ k ∈ box j \ box m, T.value (panel n j a (renew z u) k) (x k)) =
      ∏ k ∈ box j \ box m, T.value (panel n j a z k) (x k) :=
    Finset.prod_congr rfl fun _ hk => by rw [panel_far a ho z u (Finset.mem_sdiff.mp hk).2]
  rw [likelihood_part a T hm x z,likelihood_part a T hm x (renew z u),
    Resampling.part_renew,he,mul_right_comm]

theorem weight_cross (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (z : Word Y (size n j)) (u : Word Y (size n m)) :
    weight w a q T j x e z * weight w a q T m x (overwrite (box (size n j)) e z) u =
      weight w a q T j x e (renew z u) * weight w a q T m x
        (overwrite (box (size n j)) e z) (part (panel_width n hm) z) := by
  unfold weight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Resampling.mass _ _ _ _ _ _ (renew z u)),
    Resampling.mass_cross B w a q hc (panel_width n hm) e z u,likelihood_cross a T ho hm]

end UniqueCFT.Report.Arc.Posterior
end
