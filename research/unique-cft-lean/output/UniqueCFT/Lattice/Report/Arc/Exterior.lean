module

public import UniqueCFT.Lattice.Report.Arc.Tower

/-! An arbitrary exterior multiplier is unchanged by the inner
posterior sampling. No summability condition is needed on the
multiplier since the observations are finite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

theorem expect_mul_outer (x e : Site → Y) (f g : (Site → Y) → A)
    (hg : ∀ y z, (∀ i, i ∉ box (size n m) → y i = z i) → g y = g z) :
    expect w a q T m x e (fun y => f y * g y) = expect w a q T m x e f * g e := by
  rw [expect,expect,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc,hg (overwrite (box (size n m)) e z) e
    (fun i hi => by simp [overwrite,hi])]

theorem expect_exterior (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (f g : (Site → Y) → A)
    (hg : ∀ y z, (∀ i, i ∉ box (size n m) → y i = z i) → g y = g z) :
    expect w a q T j x e (fun y => f y * g y) =
      expect w a q T j x e (fun y => expect w a q T m x y f * g y) := by
  rw [expect_tower w a q T hc ho hm]
  exact congrArg (expect w a q T j x e) (funext fun y => expect_mul_outer w a q T x y f g hg)

end UniqueCFT.Report.Arc.Posterior
end
