module

public import UniqueCFT.Lattice.Report.Arc.ShiftPanel
public import UniqueCFT.Lattice.Report.Null.Resampling.ShiftBalance

/-! The posterior tower with an arbitrary coarse displacement.
The two exterior table arguments shift by different block sizes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Instrument Radial
open Projection (shift)
open Null.Resampling (Word insertAt portion)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

theorem mass_outer (x e e' : Site → Y) (he : ∀ d, d ∉ box (size n m) → e d = e' d)
    (z : Word Y (size n m)) : mass w a q T m x e z = mass w a q T m x e' z := by
  simp only [mass,normFactor,partition,weight,Resampling.mass_exterior w a B q he]

theorem shifted_cross (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (i : Site) (hm : m + latticeRadius i ≤ j)
    (x e : Site → Y) (z : Word Y (size n j)) (u : Word Y (size n m)) :
    let y := shift (n • i) (overwrite (box (size n j)) e z)
    mass w a q T j x e z * mass w a q T m (shift i x) y u =
      mass w a q T j x e (insertAt (n • i) z u) * mass w a q T m (shift i x) y
        (portion (n • i) (fine_width n i hm) z) := by
  intro y
  have hv : Resampling.mass B w a q (size n j) e z *
      Resampling.mass B w a q (size n m) y u =
      Resampling.mass B w a q (size n j) e (insertAt (n • i) z u) *
        Resampling.mass B w a q (size n m) y (portion (n • i) (fine_width n i hm) z) := by
    apply Resampling.mass_cross_of_add
    rw [add_comm]
    exact (sub_eq_sub_iff_add_eq_add.mp
      (hc.shift_difference (n • i) (fine_width n i hm) e z u)).symm
  unfold mass
  rw [mul_mul_mul_comm,mul_mul_mul_comm (normFactor _ _ _ _ _ _ _)
    (weight _ _ _ _ _ _ _ (insertAt (n • i) z u))]
  unfold weight
  rw [mul_mul_mul_comm (Resampling.mass _ _ _ _ _ _ z),
    mul_mul_mul_comm (Resampling.mass _ _ _ _ _ _ (insertAt (n • i) z u)),
    hv,likelihood_exchange a T ho i hm]

theorem expect_shift (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (i : Site) (hm : m + latticeRadius i ≤ j)
    (x e : Site → Y) (f : (Site → Y) → A) :
    expect w a q T j x e (f ∘ shift (n • i)) =
      expect w a q T j x e (fun v => expect w a q T m (shift i x) (shift (n • i) v) f) := by
  let y := fun z => shift (n • i) (overwrite (box (size n j)) e z)
  let g := fun t : Word Y (size n j) × Word Y (size n m) =>
    mass w a q T j x e t.1 * (mass w a q T m (shift i x) (y t.1) t.2 * f (y t.1))
  have he := Equiv.sum_comp (Resampling.displaced (n • i) (fine_width n i hm) Y) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  symm
  refine Eq.trans ?_ (he.trans ?_)
  · unfold expect
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hs : y (insertAt (n • i) z u) = overwrite (box (size n m)) (y z) u :=
      Resampling.shift_insert _ (fine_width n i hm) e z u
    change _ = mass w a q T j x e (insertAt (n • i) z u) *
      (mass w a q T m (shift i x) (y (insertAt (n • i) z u))
        (portion (n • i) (fine_width n i hm) z) * f (y (insertAt (n • i) z u)))
    rw [hs,mass_outer w a q T (shift i x) (overwrite (box (size n m)) (y z) u) (y z)
      (fun d hd => by simp [overwrite,hd]),←mul_assoc,←mul_assoc,
      shifted_cross w a q T hc ho i hm]
  unfold expect
  exact Finset.sum_congr rfl fun z _ => by
    simp only [g,←Finset.mul_sum,←Finset.sum_mul,mass_total,one_mul]
    rfl

end UniqueCFT.Report.Arc.Posterior
end
