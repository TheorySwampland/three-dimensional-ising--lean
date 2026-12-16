module

public import UniqueCFT.Lattice.Report.Null.Ring

/-! Lift a real residue algebra across a homomorphism whose kernel
has square zero. Twice the original order always suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Base

variable {S T : Type} [CommRing S] [CommRing T] [Algebra ℝ S] [Algebra ℝ T]

theorem square_nil (b : Base T) (f : S →ₐ[ℝ] T)
    (h : ∀ x y, f x = 0 → f y = 0 → x*y = 0) :
    (RingHom.ker (b.residue.comp f).toRingHom)^(b.order*2) = ⊥ := by
  have hh : RingHom.ker (b.residue.comp f).toRingHom = b.ideal.comap f := rfl
  have he : (b.ideal.comap f)^b.order ≤ RingHom.ker f.toRingHom := by
    refine le_trans (Ideal.le_comap_pow f (K := b.ideal) b.order) ?_
    rw [ideal,b.nil]
    exact fun _ hx => hx
  rw [hh,pow_mul,pow_two]
  exact le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => h x y (he hx) (he hy))

def squareLift (b : Base T) (f : S →ₐ[ℝ] T)
    (h : ∀ x y, f x = 0 → f y = 0 → x*y = 0) : Base S where
  residue := b.residue.comp f
  order := b.order * 2
  nil := square_nil b f h

end UniqueCFT.Report.Null.Base
end
