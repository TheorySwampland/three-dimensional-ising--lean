module

public import UniqueCFT.Lattice.Report.Arc.PairExchange

/-! A second posterior resampling of an inner aligned block leaves
the larger posterior unchanged. The proof exchanges the fine words
and uses only exact finite-algebra identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word part renew included)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

theorem mass_renew (hm : m ≤ j) (x e : Site → Y)
    (z : Word Y (size n j)) (u v : Word Y (size n m)) :
    mass w a q T m x (overwrite (box (size n j)) e (renew z u)) v =
      mass w a q T m x (overwrite (box (size n j)) e z) v := by
  simp only [mass,normFactor,partition,weight,Resampling.mass_renew w a B q (panel_width n hm)]

theorem mass_cross (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (z : Word Y (size n j)) (u : Word Y (size n m)) :
    mass w a q T j x e z * mass w a q T m x (overwrite (box (size n j)) e z) u =
      mass w a q T j x e (renew z u) * mass w a q T m x
        (overwrite (box (size n j)) e z) (part (panel_width n hm) z) := by
  unfold mass
  rw [mul_mul_mul_comm,mul_mul_mul_comm (normFactor _ _ _ _ _ _ _) (weight _ _ _ _ _ _ _ (renew z u)),
    weight_cross w a q T hc ho hm]

theorem expect_tower (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (f : (Site → Y) → A) :
    expect w a q T j x e f =
      expect w a q T j x e (fun v => expect w a q T m x v f) := by
  let g := fun t : Word Y (size n j) × Word Y (size n m) =>
    mass w a q T j x e t.1 * (mass w a q T m x (overwrite (box (size n j)) e t.1) t.2 *
      f (overwrite (box (size n j)) e t.1))
  have he := Equiv.sum_comp (Resampling.exchange (panel_width n hm) Y) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  symm
  refine Eq.trans ?_ (he.trans ?_)
  · unfold expect
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change _ = mass w a q T j x e (renew z u) *
      (mass w a q T m x (overwrite (box (size n j)) e (renew z u)) (part (panel_width n hm) z) *
        f (overwrite (box (size n j)) e (renew z u)))
    rw [mass_renew w a q T hm,←mul_assoc,←mul_assoc,mass_cross w a q T hc ho hm,
      Resampling.overwrite_renew (panel_width n hm)]
  unfold expect
  exact Finset.sum_congr rfl fun z _ => by
    simp only [g,←Finset.mul_sum,←Finset.sum_mul,mass_total,one_mul]

end UniqueCFT.Report.Arc.Posterior
end
