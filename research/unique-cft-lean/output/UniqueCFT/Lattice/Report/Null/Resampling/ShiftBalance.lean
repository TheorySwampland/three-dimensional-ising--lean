module

public import UniqueCFT.Lattice.Report.Null.Resampling.ShiftEnergy
public import UniqueCFT.Lattice.Report.Null.Resampling.Cross

/-! Conditional resampling commutes with translated subbox
resampling whenever that subbox fits into the ambient box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem shift_balance (h : RegularEnergy w a q) (i : Site) {k m : ℕ}
    (hkm : latticeRadius i + k ≤ m) (x : Site → Y) (f : (Site → Y) → A) :
    (∑ z, mass B w a q m x z *
      (∑ u, mass B w a q k (shift i (overwrite (box m) x z)) u *
        f (overwrite (box k) (shift i (overwrite (box m) x z)) u))) =
      ∑ z, mass B w a q m x z * f (shift i (overwrite (box m) x z)) := by
  let y := fun z : Word Y m => shift i (overwrite (box m) x z)
  let g := fun t : Word Y m × Word Y k =>
    mass B w a q m x t.1 * (mass B w a q k (y t.1) t.2 * f (y t.1))
  have he := Equiv.sum_comp (displaced i hkm Y) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hs : y (insertAt i z u) = overwrite (box k) (y z) u := shift_insert i hkm x z u
    have hm : mass B w a q k (y (insertAt i z u)) (portion i hkm z) =
        mass B w a q k (y z) (portion i hkm z) := by
      rw [hs]
      exact mass_exterior w a B q (fun t ht => by simp [overwrite,ht]) _
    change mass B w a q m x z * (mass B w a q k (y z) u * f (overwrite (box k) (y z) u)) =
      mass B w a q m x (insertAt i z u) *
        (mass B w a q k (y (insertAt i z u)) (portion i hkm z) * f (y (insertAt i z u)))
    rw [hm,hs,←mul_assoc,←mul_assoc]
    refine congrArg (· * _) (mass_cross_of_add B w a q ?_)
    rw [add_comm]
    exact (sub_eq_sub_iff_add_eq_add.mp (h.shift_difference i hkm x z u)).symm
  exact Finset.sum_congr rfl fun z _ => by
    simp only [g,←Finset.mul_sum,←Finset.sum_mul,mass_total,one_mul]
    rfl

end UniqueCFT.Report.Null.Resampling
end
