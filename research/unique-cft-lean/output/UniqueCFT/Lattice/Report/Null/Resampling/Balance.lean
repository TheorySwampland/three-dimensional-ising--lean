module

public import UniqueCFT.Lattice.Report.Null.Resampling.Cross

/-! Resampling an inner box preserves the large-box conditional
law. This identity holds in the finite algebra itself, including
all nilpotent components. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem balance (hc : Compatible w a q) {i j : ℕ} (hij : i ≤ j) (x : Site → Y)
    (f : (Site → Y) → A) :
    (∑ z, mass B w a q j x z *
      (∑ u, mass B w a q i (overwrite (box j) x z) u *
        f (overwrite (box i) (overwrite (box j) x z) u))) =
      ∑ z, mass B w a q j x z * f (overwrite (box j) x z) := by
  let g := fun t : Word Y j × Word Y i =>
    mass B w a q j x t.1 * (mass B w a q i (overwrite (box j) x t.1) t.2 *
      f (overwrite (box j) x t.1))
  have he := Equiv.sum_comp (exchange hij Y) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change _ = mass B w a q j x (renew z u) *
      (mass B w a q i (overwrite (box j) x (renew z u)) (part hij z) *
        f (overwrite (box j) x (renew z u)))
    rw [mass_renew w a B q hij,←mul_assoc,←mul_assoc,mass_cross B w a q hc hij,
      overwrite_renew hij]
  exact Finset.sum_congr rfl fun z _ => by
    simp only [g,←Finset.mul_sum,←Finset.sum_mul,mass_total,one_mul]

end UniqueCFT.Report.Null.Resampling
end
