module

public import UniqueCFT.Lattice.Report.Arc.Shift
public import UniqueCFT.Lattice.Report.Arc.PosteriorBound

/-! Translation covariance at the actual posterior. Each displacement
of coarse cells corresponds to the block-scaled fine displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

theorem massGrowth (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y) :
    MassGrowth w a q T := by
  intro l
  obtain ⟨d,C,hC,hb⟩ := estimate w a q T l
  exact ⟨d,C,hC,fun j x e => (hb j x e).1⟩

theorem Solved.shift (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (i : Site) (f : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i (reverse w a q T f) = reverse w a q T (shiftA A Y (n • i) f) :=
  h.shift_of_growth hc ho (massGrowth w a q T) i f

theorem Solved.shift_pow (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (i : Site) (f : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i (reverse w a q T f) = reverse w a q T (((shiftA A Y i)^n) f) := by
  rw [shiftA_pow]
  exact h.shift hc ho i f

end UniqueCFT.Report.Arc.Posterior
end
